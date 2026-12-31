import Proof.Load

/-!
# The general theorem: what it says, and what has to be checked for it

White has a king, a knight and the pawns d2 and e2. Black has a king and at most three pawns, on any of the eight squares
c6, d6, e6, f6, c7, d7, e7, f7. White's king and knight stand anywhere in White's half of the board, Black's king anywhere in his.
White is to move, and the position is legal. Then White wins. Level 9's starting position is one of these.

This file says what a legal position of this kind is (`setup`, `Legal`), and shows that a book which passes proves the theorem
for all of them at once (`forces_of_accepted`). The book itself comes in `Results/General.lean`.
-/

open Square

/-- A square by its number: a1 is 0, b1 is 1, …, h8 is 63. -/
private def sq (n : Nat) (h : n < 64 := by decide) : Square := ⟨n, h⟩

def d2 : Square := sq 11
def e2 : Square := sq 12

/-- c6, d6, e6, f6, c7, d7, e7, f7 -/
def block : List Square := [sq 42, sq 43, sq 44, sq 45, sq 50, sq 51, sq 52, sq 53]

/-- The position with White's king on `K`, his knight on `N` and pawns on d2 and e2,
    Black's king on `k` and his pawns on the squares of `P`. White is to move. -/
def setup (K k N : Square) (P : List Square) : Position where
  board := Vector.ofFn fun (s : Square) =>
    if s = K then some ⟨.white, .king⟩
    else if s = k then some ⟨.black, .king⟩
    else if s = N then some ⟨.white, .knight⟩
    else if s = d2 ∨ s = e2 then some ⟨.white, .pawn⟩
    else if s ∈ P then some ⟨.black, .pawn⟩
    else none
  turn := .white
  jumped := none

/-- No two men on the same square, and Black, who has just moved, isn't in check. -/
def Legal (K k N : Square) (P : List Square) : Prop :=
  (K :: k :: N :: d2 :: e2 :: P).Nodup ∧ (setup K k N P).board.inCheck .black = false

instance (K k N P) : Decidable (Legal K k N P) := inferInstanceAs (Decidable (_ ∧ _))

/-! ## All cases as lists -/

/-- All ways to pick some of the elements of a list. -/
def picks {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: l => picks l ++ (picks l).map (a :: ·)

theorem mem_picks {α : Type} {P l : List α} (h : P.Sublist l) : P ∈ picks l := by
  induction h with
  | slnil => simp [picks]
  | cons a _ ih => exact List.mem_append_left _ ih
  | cons_cons a _ ih => exact List.mem_append_right _ (List.mem_map.2 ⟨_, ih, rfl⟩)

def ownHalf : List Square := Square.all.filter (·.rank < 4)
def hisHalf : List Square := Square.all.filter (4 ≤ ·.rank)
def pawnSets : List (List Square) := (picks block).filter (·.length ≤ 3)

/-- Is `ok` true in every case? (The squares of White's half are the numbers below 32. They are shared out among eight tasks.) -/
def everyCase (ok : Square → Square → Square → List Square → Bool) : Bool :=
  Book.allBelow 32 8 fun i => hisHalf.all fun k => ownHalf.all fun N => pawnSets.all fun P => ok (Fin.ofNat 64 i) k N P

theorem everyCase_spec {ok : Square → Square → Square → List Square → Bool} (h : everyCase ok = true) {K k N : Square} {P : List Square}
    (hK : K.rank < 4) (hk : 4 ≤ k.rank) (hN : N.rank < 4) (hP : P.Sublist block) (three : P.length ≤ 3) : ok K k N P = true := by
  have h := Book.allBelow_spec (by decide) h K.val (by unfold rank at hK; omega)
  rw [show Fin.ofNat 64 K.val = K from Fin.ext (Nat.mod_eq_of_lt K.isLt)] at h
  simp only [List.all_eq_true] at h
  exact h k (List.mem_filter.2 ⟨Square.mem_all k, by simpa using hk⟩)
    N (List.mem_filter.2 ⟨Square.mem_all N, by simpa using hN⟩) P (List.mem_filter.2 ⟨mem_picks hP, by simpa using three⟩)

/-- Two white pawns and three black ones at most. -/
def room : Room := ⟨2, 3⟩

/-- The numbers of all legal cases, in a fixed order: White's king from a1 to h4, then Black's king, then the knight, then the pawns. -/
def starts : Array Nat :=
  ((List.range 32).map fun i => Task.spawn fun _ => Id.run do
    let K : Square := Fin.ofNat 64 i
    let mut a := Array.emptyWithCapacity 80000
    for k in hisHalf do for N in ownHalf do for P in pawnSets do
      if Legal K k N P then a := a.push (name room (setup K k N P))
    return a).foldl (fun all t => all ++ t.get) #[]

/-- The whole check: every line of the book passes, and every legal case has a line that takes fewer than `n` more moves. -/
def accepted (n : Nat) (text : String) : Bool :=
  let b := Book.load .white room starts text
  b.allWin && everyCase fun K k N P => !decide (Legal K k N P) || b.hasWithin n (setup K k N P)

theorem forces_of_accepted {n : Nat} {text : String} (h : accepted (n + 1) text = true)
    {K k N : Square} {P : List Square}
    (hK : K.rank < 4) (hk : 4 ≤ k.rank) (hN : N.rank < 4) (hP : P.Sublist block) (three : P.length ≤ 3) (legal : Legal K k N P) :
    Forces .white (2 * n + 1) (setup K k N P) := by
  simp only [accepted, Bool.and_eq_true] at h
  have c := everyCase_spec h.2 hK hk hN hP three
  simp only [legal, decide_true, Bool.not_true, Bool.false_or] at c
  exact Book.forces h.1 c
