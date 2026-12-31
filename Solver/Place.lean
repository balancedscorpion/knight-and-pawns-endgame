import Solver.Solved
import Solver.MirrorClock

/-!
# Pawns on any files

Here the solver's results are said in plain words: where the kings, the knight and the pawns stand.

* `wins_of_whiteWins`: any placement of the pawns, the kings and the knight.
* `won_of_complete`: White's pawns on any files of rank 2, Black's on any files of rank 7, the pieces at home.
-/

open Solve

/-- White: king on `K`, knight on `N`, pawns on the squares of `W`. Black: king on `k`, pawns on the squares of `B`. White is to move. -/
def place (K N : Square) (W : List Square) (k : Square) (B : List Square) : Position where
  board := Vector.ofFn fun (s : Square) =>
    if s = K then some ⟨.white, .king⟩
    else if s = k then some ⟨.black, .king⟩
    else if s ∈ W then some ⟨.white, .pawn⟩
    else if s ∈ B then some ⟨.black, .pawn⟩
    else if s = N then some ⟨.white, .knight⟩
    else none
  turn := .white
  jumped := none

theorem place_get (K N k s : Square) (W B : List Square) : (place K N W k B).board[s] =
    if s = K then some ⟨.white, .king⟩ else if s = k then some ⟨.black, .king⟩ else if s ∈ W then some ⟨.white, .pawn⟩
    else if s ∈ B then some ⟨.black, .pawn⟩ else if s = N then some ⟨.white, .knight⟩ else none := by simp [place]

theorem place_eq {p : Position} {K N k : Square} {W B : List Square} (turn : p.turn = .white) (jumped : p.jumped = none)
    (h : ∀ s : Square, p.board[s] = (place K N W k B).board[s]) : p = place K N W k B := by
  obtain ⟨b, t, j⟩ := p
  cases turn; cases jumped
  exact Position.mk.injEq .. |>.mpr ⟨Board.ext_squares h, rfl, rfl⟩

/-- The order in which the pawns are listed doesn't matter. -/
theorem place_congr {K N k : Square} {W W' B B' : List Square} (hW : ∀ s, s ∈ W ↔ s ∈ W') (hB : ∀ s, s ∈ B ↔ s ∈ B') : place K N W k B = place K N W' k B' :=
  place_eq rfl rfl fun s => by rw [place_get, place_get]; simp only [hW, hB]

theorem place_mirror (K N k : Square) (W B : List Square) :
    (place K N W k B).mirror = place K.mirror N.mirror (W.map Square.mirror) k.mirror (B.map Square.mirror) := by
  refine place_eq rfl rfl fun s => ?_
  have m : ∀ l : List Square, s.mirror ∈ l ↔ s ∈ l.map Square.mirror := fun l => by
    rw [List.mem_map]; exact ⟨fun h => ⟨_, h, s.mirror_mirror⟩, fun ⟨t, ht, e⟩ => by rw [← e, t.mirror_mirror]; exact ht⟩
  rw [show (place K N W k B).mirror.board = (place K N W k B).board.mirror from rfl, Board.get_mirror, place_get, place_get]
  simp only [Square.mirror_eq, m]

namespace Solve

def bits (l : List Square) : UInt64 := l.foldl (fun b s => b ||| single s) 0

theorem mem_bits (l : List Square) (t : Square) : mem (bits l) t = decide (t ∈ l) := by
  have key : ∀ (l : List Square) (a : UInt64), mem (l.foldl (fun b s => b ||| single s) a) t = (mem a t || decide (t ∈ l)) := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons s l ih => intro a; rw [List.foldl_cons, ih, mem_or, mem_single]; simp only [List.mem_cons]; grind
  rw [bits, key, mem_zero, Bool.false_or]

/-- The same for the solver. -/
def start (K N : Square) (W : List Square) (k : Square) (B : List Square) : Start := ⟨{ W := bits W, B := bits B }, K, k, N⟩

theorem start_pos (K N k : Square) (W B : List Square) : (start K N W k B).pos = place K N W k B := by
  refine place_eq rfl rfl fun s => ?_
  rw [place_get, show (start K N W k B).pos.board = Men.board { W := bits W, B := bits B } K k N from rfl, Men.get_board]
  simp only [Men.man, mem_bits, mem_zero, Men.third, decide_eq_true_eq, Bool.false_eq_true, ite_false]

/-- d5 and e5 -/
def center : List Square := [⟨35, by decide⟩, ⟨36, by decide⟩]

/-- As long as Black has `wait` pawns or more, White's pawns don't step beyond rank `high`. (With `high = 2` they stay at home.)
One of them becomes a queen only if Black has `most` pawns or fewer, and the knight then stands on one of the `posts`, or he is gone. -/
def plan (wait high most : Nat) (posts : List Square) : Plan where
  step m := count m.B < wait || (squares m.W).all (·.rank < high)
  crown m := count m.B ≤ most
  posts := posts

end Solve

/-! ## Any placement at all -/

/-- Does the solver find that White wins, if he follows this plan? -/
def proves (P : Plan) (K N : Square) (W : List Square) (k : Square) (B : List Square) : Bool := wins 4 P [start K N W k B]

theorem wins_of_proves (P : Plan) (K N : Square) (W : List Square) (k : Square) (B : List Square) (h : proves P K N W k B = true) :
    Wins .white (⟨place K N W k B, 0⟩ : Clocked) := by
  have := wins_true 4 P _ h _ (List.mem_singleton.2 rfl)
  rwa [start_pos] at this

/-- Where White's king, his knight and his pawns stand, and Black's king and his pawns. (Without a knight, the king's square stands for him.) -/
def Position.squares (p : Position) : Square × Square × List Square × Square × List Square :=
  let of (m : Man) := Square.all.filter fun s => p.board[s] = some m
  let K := (of ⟨.white, .king⟩).headD 0
  (K, (of ⟨.white, .knight⟩).headD K, of ⟨.white, .pawn⟩, (of ⟨.black, .king⟩).headD 0, of ⟨.black, .pawn⟩)

/-- The same for a position from a picture of the board. If there are other men on it, the answer is no. -/
def whiteWins (P : Plan) (p : Position) : Bool :=
  match p.squares with
  | (K, N, W, k, B) => decide (place K N W k B = p) && proves P K N W k B

/-- **Theorem 10.** Wherever the men stand: if `whiteWins` says yes, White wins, although the 50-move rule is played. -/
theorem wins_of_whiteWins (P : Plan) (p : Position) (h : whiteWins P p = true) : Wins .white (⟨p, 0⟩ : Clocked) := by
  unfold whiteWins at h
  generalize p.squares = q at h
  obtain ⟨K, N, W, k, B⟩ := q
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← h.1]; exact wins_of_proves P K N W k B h.2

/-! ## The pieces at home -/

def rank2 (f : Fin 8) : Square := ⟨8 + f.val, by omega⟩
def rank7 (f : Fin 8) : Square := ⟨48 + f.val, by omega⟩
def b1 : Square := ⟨1, by decide⟩
def d1 : Square := ⟨3, by decide⟩
def e1 : Square := ⟨4, by decide⟩
def g1 : Square := ⟨6, by decide⟩
def d8 : Square := ⟨59, by decide⟩
def e8 : Square := ⟨60, by decide⟩

/-- The kings on e1 and e8, the knight on `N`, White's pawns on the files `w` of rank 2, Black's on the files `b` of rank 7. White is to move. -/
def home (N : Square) (w b : List (Fin 8)) : Position := place e1 N (w.map rank2) e8 (b.map rank7)

/-- The same with the kings on d1 and d8: mirror images of positions with the kings on e1 and e8. -/
def home' (N : Square) (w b : List (Fin 8)) : Position := place d1 N (w.map rank2) d8 (b.map rank7)

/-- The files from the other side: a for h, b for g, and so on. -/
def otherSide (l : List (Fin 8)) : List (Fin 8) := (l.map Fin.rev).reverse

theorem mem_otherSide {l : List (Fin 8)} {g : Fin 8 → Square} (h : ∀ f, (g f.rev).mirror = g f) (s : Square) : s ∈ l.map g ↔ s ∈ ((otherSide l).map g).map Square.mirror := by
  simp only [otherSide, List.map_reverse, List.mem_reverse, List.map_map, List.mem_map, Function.comp_apply, h]

theorem home_mirror (w b : List (Fin 8)) : home g1 w b = (home' b1 (otherSide w) (otherSide b)).mirror ∧ home b1 w b = (home' g1 (otherSide w) (otherSide b)).mirror := by
  have h2 : ∀ f, (rank2 f.rev).mirror = rank2 f := by decide
  have h7 : ∀ f, (rank7 f.rev).mirror = rank7 f := by decide
  constructor <;> simp only [home, home', place_mirror]
  · exact place_congr (mem_otherSide h2) (mem_otherSide h7)
  · exact place_congr (mem_otherSide h2) (mem_otherSide h7)

/-! ## Many formations at once -/

/-- White's files, Black's files, and which of the four ways the pieces stand at home:
0 and 1: kings on e1 and e8, knight on g1 or b1. 2 and 3: kings on d1 and d8, knight on b1 or g1. -/
abbrev Claim := List (Fin 8) × List (Fin 8) × Fin 4

namespace Claim

def pos : Claim → Position
  | (w, b, 0) => home g1 w b
  | (w, b, 1) => home b1 w b
  | (w, b, 2) => home' b1 w b
  | (w, b, 3) => home' g1 w b

def start : Claim → Start
  | (w, b, 0) => Solve.start e1 g1 (w.map rank2) e8 (b.map rank7)
  | (w, b, 1) => Solve.start e1 b1 (w.map rank2) e8 (b.map rank7)
  | (w, b, 2) => Solve.start d1 b1 (w.map rank2) d8 (b.map rank7)
  | (w, b, 3) => Solve.start d1 g1 (w.map rank2) d8 (b.map rank7)

theorem start_pos (c : Claim) : c.start.pos = c.pos := by
  obtain ⟨w, b, h⟩ := c
  match h with
  | 0 => exact Solve.start_pos ..
  | 1 => exact Solve.start_pos ..
  | 2 => exact Solve.start_pos ..
  | 3 => exact Solve.start_pos ..

/-- White wins, although the 50-move rule is played. -/
def Won (c : Claim) : Prop := Wins .white (⟨c.pos, 0⟩ : Clocked)

theorem say_g1 {w b : List (Fin 8)} (h : Won (w, b, 0)) : Wins .white (⟨home g1 w b, 0⟩ : Clocked) := h
theorem say_b1 {w b : List (Fin 8)} (h : Won (w, b, 1)) : Wins .white (⟨home b1 w b, 0⟩ : Clocked) := h

theorem won_g1 {w b : List (Fin 8)} (h : Won (otherSide w, otherSide b, 2)) : Won (w, b, 0) := by
  refine Clocked.wins_mirror ?_
  show Wins .white (⟨(home g1 w b).mirror, 0⟩ : Clocked)
  rw [(home_mirror w b).1, Position.mirror_mirror]; exact h

theorem won_b1 {w b : List (Fin 8)} (h : Won (otherSide w, otherSide b, 3)) : Won (w, b, 1) := by
  refine Clocked.wins_mirror ?_
  show Wins .white (⟨(home b1 w b).mirror, 0⟩ : Clocked)
  rw [(home_mirror w b).2, Position.mirror_mirror]; exact h

end Claim

/-- What the solver is asked in one go. In `black`, Black's formations, for instance `"abc abd"`. If the pieces win from some of their four homes only,
it says from which: `"abc:1011"`. -/
structure Batch where
  plan : Plan
  white : String
  black : String

/-- `"cde"` stands for the files c, d and e, `"-"` for no file at all. -/
def filesOf (s : String) : List (Fin 8) := (s.toList.filter (·.isAlpha)).map fun c => Fin.ofNat 8 (c.toNat - 'a'.toNat)

def Batch.claims (B : Batch) : List Claim :=
  (B.black.splitOn " ").flatMap fun row =>
    let (b, homes) := match row.splitOn ":" with
      | [b, h] => (b, h)
      | _ => (row, "1111")
    (List.finRange 4).filterMap fun h => if homes.toList[h.val]? = some '1' then some (filesOf B.white, filesOf b, h) else none

/-- The solver is asked. -/
def Batch.ok (B : Batch) (tasks : Nat) : Bool := wins tasks B.plan (B.claims.map Claim.start)

theorem Batch.won {B : Batch} (tasks : Nat) (h : B.ok tasks = true) (c : Claim) (hc : c ∈ B.claims) : c.Won := by
  have := wins_true tasks B.plan _ h c.start (List.mem_map.2 ⟨c, hc, rfl⟩)
  rwa [Claim.start_pos] at this

abbrev Formation := List (Fin 8) × List (Fin 8)

/-- All ways to pick some of the files. -/
def Solve.someOf : List (Fin 8) → List (List (Fin 8))
  | [] => [[]]
  | a :: l => someOf l ++ (someOf l).map (a :: ·)

theorem Solve.mem_someOf {P l : List (Fin 8)} (h : P.Sublist l) : P ∈ someOf l := by
  induction h with
  | slnil => simp [someOf]
  | cons a _ ih => exact List.mem_append_left _ ih
  | cons_cons a _ ih => exact List.mem_append_right _ (List.mem_map.2 ⟨_, ih, rfl⟩)

/-- All ways to put two pawns on eight files, and three at most. -/
def twoFiles : List (List (Fin 8)) := (someOf (List.finRange 8)).filter (·.length = 2)
def threeFiles : List (List (Fin 8)) := (someOf (List.finRange 8)).filter (·.length ≤ 3)

/-- Every formation is among the claims, itself or its mirror image, or it is an exception. -/
def complete (claims : List Claim) (openG1 openB1 : List Formation) : Bool :=
  twoFiles.all fun w => threeFiles.all fun b =>
    (openG1.contains (w, b) || claims.contains (w, b, 0) || claims.contains (otherSide w, otherSide b, 2)) &&
    (openB1.contains (w, b) || claims.contains (w, b, 1) || claims.contains (otherSide w, otherSide b, 3))

theorem won_of_complete {claims : List Claim} {openG1 openB1 : List Formation} (won : ∀ c ∈ claims, c.Won) (h : complete claims openG1 openB1 = true)
    {w b : List (Fin 8)} (hw : w.Sublist (List.finRange 8)) (two : w.length = 2) (hb : b.Sublist (List.finRange 8)) (three : b.length ≤ 3) :
    ((w, b) ∉ openG1 → Wins .white (⟨home g1 w b, 0⟩ : Clocked)) ∧ ((w, b) ∉ openB1 → Wins .white (⟨home b1 w b, 0⟩ : Clocked)) := by
  have hw : w ∈ twoFiles := List.mem_filter.2 ⟨mem_someOf hw, by simpa using two⟩
  have hb : b ∈ threeFiles := List.mem_filter.2 ⟨mem_someOf hb, by simpa using three⟩
  have all := List.all_eq_true.1 (List.all_eq_true.1 h w hw) b hb
  rw [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at all
  constructor
  · intro no
    rcases all.1 with (g | g) | g
    · exact absurd (List.contains_iff_mem.1 g) no
    · exact Claim.say_g1 (won _ (List.contains_iff_mem.1 g))
    · exact Claim.say_g1 (Claim.won_g1 (won _ (List.contains_iff_mem.1 g)))
  · intro no
    rcases all.2 with (g | g) | g
    · exact absurd (List.contains_iff_mem.1 g) no
    · exact Claim.say_b1 (won _ (List.contains_iff_mem.1 g))
    · exact Claim.say_b1 (Claim.won_b1 (won _ (List.contains_iff_mem.1 g)))
