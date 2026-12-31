import Proof.Mirror
import Std.Data.HashMap

/-!
# Books, and why they can be trusted

A *book* lists positions in which one side is to move, with the move that side plays in each of them.
For a win, each line also says how many more moves it takes at most.

`Book.winLine` and `Book.holdLine` check one line. They look one move ahead and no further:
play the move, go through all answers, and find each of them, or its mirror image, in the book.

* `Book.wins`   if every line of a book passes `winLine`, that side forces checkmate from every position in it
* `Book.holds`  if every line of a book passes `holdLine`, that side can't be checkmated by force from any position in it

Both hold for every position of chess. How a book was found doesn't matter: a wrong book doesn't pass.
-/

/-! ## Positions as numbers

A book may have millions of lines, so its positions are kept as numbers. Every position with one king on each side
and no pawns on the first and last rank has such a number. `encode` only says where to look: what is found there is compared as a position. -/

/-- For how many pawns of each side a book has room. Other men always have room. -/
structure Room where
  white : Nat
  black : Nat

/-- Pawns only get fewer. So the room that a position needs is enough for everything that can come after it. -/
def Position.room (p : Position) : Room :=
  let count (c : Side) := (Square.all.filter fun s => p.board[s] = some ⟨c, .pawn⟩).length
  ⟨count .white, count .black⟩

private def pieces : List Man :=
  [⟨.white, .knight⟩, ⟨.white, .queen⟩, ⟨.white, .rook⟩, ⟨.white, .bishop⟩, ⟨.black, .knight⟩, ⟨.black, .queen⟩, ⟨.black, .rook⟩, ⟨.black, .bishop⟩]

def encode (r : Room) (p : Position) : Nat := Id.run do
  let mut K := 0; let mut k := 0; let mut white := 0; let mut black := 0; let mut others := 0
  for s in Square.all do
    match p.board[s] with
    | none => pure ()
    | some ⟨.white, .king⟩ => K := s.val
    | some ⟨.black, .king⟩ => k := s.val
    | some ⟨.white, .pawn⟩ => white := white * 49 + (s.val - 7)
    | some ⟨.black, .pawn⟩ => black := black * 49 + (s.val - 7)
    | some m => others := others * 513 + (1 + 64 * pieces.idxOf m + s.val)
  let over := match p.jumped with
    | none => 0
    | some s => 1 + s.file
  return K + 64 * (k + 64 * (white + 49 ^ r.white * (black + 49 ^ r.black * (over + 9 * others))))

/-- The same number for a position and its mirror image. -/
def name (r : Room) (p : Position) : Nat := min (encode r p) (encode r p.mirror)

private def put (b : Board) (s : Nat) (m : Man) : Board := if h : s < 64 then b.set s (some m) else b

private def putPawns (m : Man) : Nat → Nat → Board → Board
  | 0, _, b => b
  | n + 1, c, b => if c = 0 then b else putPawns m n (c / 49) (if c % 49 = 0 then b else put b (c % 49 + 7) m)

private def putOthers : Nat → Nat → Board → Board
  | 0, _, b => b
  | n + 1, c, b => if c = 0 then b else
      let x := c % 513 - 1
      putOthers n (c / 513) (match pieces[x / 64]? with
        | some m => put b (x % 64) m
        | none => b)

def decode (r : Room) (turn : Side) (c : Nat) : Position :=
  let w := 49 ^ r.white; let b := 49 ^ r.black
  let K := c % 64; let c := c / 64
  let k := c % 64; let c := c / 64
  let white := c % w; let c := c / w
  let black := c % b; let c := c / b
  let over := c % 9; let others := c / 9
  let kings := put (put (Vector.replicate 64 none) K ⟨.white, .king⟩) k ⟨.black, .king⟩
  let pawns := putPawns ⟨.black, .pawn⟩ r.black black (putPawns ⟨.white, .pawn⟩ r.white white kings)
  { board := putOthers 64 others pawns
    turn := turn
    jumped := if h : 0 < over ∧ over < 9 then some ⟨(if turn = .white then 40 else 16) + (over - 1), by split <;> omega⟩ else none }

/-! ## The book and its lines -/

structure Book where
  /-- Whose moves the book gives. In every position of the book this side is to move. -/
  side  : Side
  room  : Room
  codes : Array Nat
  /-- The move to play in each line: its place in the list `Position.tries`. -/
  plays : ByteArray
  /-- How many more moves it takes after this one, at most. -/
  left  : ByteArray
  /-- In which line a position is. -/
  index : Std.HashMap Nat Nat

namespace Book

def size (b : Book) : Nat := b.codes.size
def position (b : Book) (i : Nat) : Position := decode b.room b.side (b.codes.getD i 0)
def play (b : Book) (i : Nat) : Nat := (b.plays.get! i).toNat
def rest (b : Book) (i : Nat) : Nat := (b.left.get! i).toNat

/-- Is the position, or its mirror image, in line `i`? -/
def isIn (b : Book) (i : Nat) (p : Position) : Bool :=
  let q := b.position i
  decide (i < b.size) && (decide (q = p) || decide (q = p.mirror))

/-- Does the position have a line in the book? -/
def has (b : Book) (p : Position) : Bool := b.isIn (b.index.getD (name b.room p) 0) p

/-- Does it have one that takes fewer than `n` more moves? -/
def hasWithin (b : Book) (n : Nat) (p : Position) : Bool :=
  let i := b.index.getD (name b.room p) 0
  decide (b.rest i < n) && b.isIn i p

/-- The position after the book's move, if that move is legal. -/
def after (b : Book) (i : Nat) : Option Position :=
  let p := b.position i
  match p.tries[b.play i]? with
  | none => none
  | some m => p.result m

/-- The move is legal, and it is checkmate, or there are answers and each of them leads to a line that takes fewer moves. -/
def winLine (b : Book) (i : Nat) : Bool :=
  match b.after i with
  | none => false
  | some q =>
    let answers := q.moves
    if answers.isEmpty then q.board.inCheck q.turn else answers.all (b.hasWithin (b.rest i))

/-- The move is legal and every answer leads to a line of the book. Or the side to move is stalemated. -/
def holdLine (b : Book) (i : Nat) : Bool :=
  match b.after i with
  | none => let p := b.position i; p.moves.isEmpty && !p.board.inCheck p.turn
  | some q => q.moves.all b.has

/-! ## The proofs -/

theorem isIn_spec {b : Book} {i : Nat} {p : Position} (h : b.isIn i p = true) : i < b.size ∧ (b.position i = p ∨ b.position i = p.mirror) := by
  simpa only [isIn, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using h

theorem has_spec {b : Book} {p : Position} (h : b.has p = true) : ∃ i, i < b.size ∧ (b.position i = p ∨ b.position i = p.mirror) := ⟨_, isIn_spec h⟩

theorem hasWithin_spec {b : Book} {n : Nat} {p : Position} (h : b.hasWithin n p = true) :
    ∃ i, i < b.size ∧ b.rest i < n ∧ (b.position i = p ∨ b.position i = p.mirror) := by
  simp only [hasWithin, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨_, (isIn_spec h.2).1, h.1, (isIn_spec h.2).2⟩

theorem result_turn {p q : Position} {m : Move} (h : p.result m = some q) : q.turn = p.turn.other := by
  simp only [Position.result] at h; split at h
  · cases h
  · cases h; rfl

@[simp] theorem turn_position (b : Book) (i : Nat) : (b.position i).turn = b.side := rfl

-- so that Lean compares positions by name instead of square by square
attribute [local irreducible] Board.mirror Board.inCheck Position.tries Position.result decode

theorem after_spec {b : Book} {i : Nat} {q : Position} (h : b.after i = some q) :
    q ∈ (b.position i).moves ∧ q.turn = b.side.other := by
  simp only [after] at h
  split at h
  · cases h
  · rename_i m hm
    exact ⟨List.mem_filterMap.2 ⟨m, List.mem_of_getElem? hm, h⟩, (result_turn h).trans (by rw [turn_position])⟩

/-- **Theorem 5.** If every line passes, the book's side forces checkmate from each of its positions, in at most one move more than `rest` says. -/
theorem wins (b : Book) (ok : ∀ i, i < b.size → b.winLine i = true) :
    ∀ n i, i < b.size → b.rest i ≤ n → Forces b.side (2 * n + 1) (b.position i) := by
  intro n
  induction n with
  | zero =>
    intro i hi hn
    have h := ok i hi
    simp only [winLine] at h
    split at h
    · cases h
    · rename_i q hq
      obtain ⟨mem, turn⟩ := after_spec hq
      split at h
      · rename_i none
        refine Or.inr (Or.inl ⟨turn_position b i, q, mem, ?_, List.isEmpty_iff.1 none, h⟩)
        show q.turn ≠ b.side; rw [turn]; simp
      · rename_i some
        obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ (fun e => some (List.isEmpty_iff.2 e))
        obtain ⟨j, _, lt, _⟩ := hasWithin_spec (List.all_eq_true.1 h r hr)
        omega
  | succ n ih =>
    intro i hi hn
    have h := ok i hi
    simp only [winLine] at h
    split at h
    · cases h
    · rename_i q hq
      obtain ⟨mem, turn⟩ := after_spec hq
      have foe : q.turn ≠ b.side := by rw [turn]; simp
      split at h
      · rename_i none
        exact Forces.mono (n := 1) (Or.inr (Or.inl ⟨turn_position b i, q, mem, foe, List.isEmpty_iff.1 none, h⟩)) (by omega)
      · rename_i some
        refine Or.inr (Or.inl ⟨turn_position b i, q, mem, Or.inr (Or.inr ⟨foe, fun e => some (List.isEmpty_iff.2 e), fun r hr => ?_⟩)⟩)
        obtain ⟨j, hj, lt, e | e⟩ := hasWithin_spec (List.all_eq_true.1 h r hr)
        · exact e ▸ ih j hj (by omega)
        · exact Forces.of_mirror (e ▸ ih j hj (by omega))

/-- **Theorem 6.** If every line passes, the other side can't force checkmate from any position of the book. -/
theorem holds (b : Book) (ok : ∀ i, i < b.size → b.holdLine i = true) :
    ∀ i, i < b.size → ¬ Wins b.side.other (b.position i) := by
  -- the positions of the book, their mirror images, and what the book's moves lead to
  let S : Position → Prop := fun p => ∃ i, i < b.size ∧ (b.position i = p ∨ b.position i = p.mirror)
  have L : HoldList b.side fun p => S p ∨ (p.turn ≠ b.side ∧ ∀ q ∈ p.moves, S q) := by
    refine ⟨?_, ?_⟩
    · rintro p (⟨i, hi, e⟩ | ⟨no, _⟩) t
      · have h := ok i hi
        simp only [holdLine] at h
        split at h
        · simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at h
          rcases e with e | e
          · subst e; exact Or.inl h
          · rw [e] at h
            have none := Position.moves_mirror_nil h.1; rw [Position.mirror_mirror] at none
            exact Or.inl ⟨none, (Board.inCheck_mirror p.board p.turn).symm.trans h.2⟩
        · rename_i q hq
          obtain ⟨mem, turn⟩ := after_spec hq
          have foe : q.turn ≠ b.side := by rw [turn]; simp
          have all : ∀ r ∈ q.moves, S r := fun r hr => has_spec (List.all_eq_true.1 h r hr)
          rcases e with e | e
          · subst e; exact Or.inr ⟨q, mem, Or.inr ⟨foe, all⟩⟩
          · rw [e] at mem
            refine Or.inr ⟨q.mirror, Position.mem_moves_mirror mem, Or.inr ⟨foe, fun r hr => ?_⟩⟩
            obtain ⟨j, hj, e⟩ := all r.mirror (Position.mem_moves_mirror hr)
            exact ⟨j, hj, by rw [Position.mirror_mirror] at e; exact e.symm⟩
      · exact absurd t no
    · rintro p (⟨i, hi, e⟩ | ⟨_, all⟩) t
      · have : p.turn = b.side := by
          rcases e with e | e
          · rw [← e]; exact turn_position b i
          · exact (congrArg Position.turn e).symm.trans (turn_position b i)
        exact absurd this t
      · exact fun q hq => Or.inl (all q hq)
  exact fun i hi => L.not_wins (Or.inl ⟨i, hi, Or.inl rfl⟩)

/-! ## Checking all lines, several at a time -/

/-- Is `ok` true for the `n` numbers from `a` on? -/
def allFrom (ok : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, a => ok a && allFrom ok n (a + 1)

theorem allFrom_spec {ok : Nat → Bool} : ∀ n a, allFrom ok n a = true → ∀ i, i < n → ok (a + i) = true
  | n + 1, a, h, 0, _ => (Bool.and_eq_true _ _ ▸ h).1
  | n + 1, a, h, i + 1, lt => by
    have := allFrom_spec n (a + 1) (Bool.and_eq_true _ _ ▸ h).2 i (by omega)
    rwa [Nat.add_right_comm, Nat.add_assoc] at this

/-- Is `ok` true for every number below `n`? The numbers are shared out among `parts` tasks. -/
def allBelow (n parts : Nat) (ok : Nat → Bool) : Bool :=
  let share := n / parts + 1
  ((List.range parts).map fun k => Task.spawn fun _ => allFrom (fun i => decide (n ≤ i) || ok i) share (k * share)).all Task.get

theorem allBelow_spec {n parts : Nat} {ok : Nat → Bool} (some : 0 < parts) (h : allBelow n parts ok = true) :
    ∀ i, i < n → ok i = true := by
  intro i hi
  simp only [allBelow, List.all_map, List.all_eq_true, List.mem_range, Function.comp] at h
  have pos : 0 < n / parts + 1 := Nat.succ_pos _
  have lt : i / (n / parts + 1) < parts := by
    rw [Nat.div_lt_iff_lt_mul pos, Nat.mul_add, Nat.mul_one]
    have := Nat.div_add_mod n parts; have := Nat.mod_lt n some; omega
  have := allFrom_spec _ _ (h _ lt) (i % (n / parts + 1)) (Nat.mod_lt _ pos)
  rw [show i / (n / parts + 1) * (n / parts + 1) + i % (n / parts + 1) = i by rw [Nat.mul_comm]; exact Nat.div_add_mod i _] at this
  simpa [Nat.not_le.2 hi] using this

def allWin (b : Book) : Bool := allBelow b.size 8 b.winLine
def allHold (b : Book) : Bool := allBelow b.size 8 b.holdLine

/-- A position the book has, with fewer than `n` more moves to go after the first, is won within `2 * n - 1` half-moves. -/
theorem forces {b : Book} (ok : b.allWin = true) {n : Nat} {p : Position} (h : b.hasWithin (n + 1) p = true) : Forces b.side (2 * n + 1) p := by
  obtain ⟨i, hi, lt, e⟩ := hasWithin_spec h
  have f := b.wins (allBelow_spec (by decide) ok) n i hi (by omega)
  rcases e with e | e
  · exact e ▸ f
  · exact Forces.of_mirror (e ▸ f)

theorem not_lost {b : Book} (ok : b.allHold = true) {p : Position} (h : b.has p = true) : ¬ Wins b.side.other p := by
  obtain ⟨i, hi, e⟩ := has_spec h
  have f := b.holds (allBelow_spec (by decide) ok) i hi
  rcases e with e | e
  · exact e ▸ f
  · rw [e] at f; exact fun w => f (wins_mirror.2 w)

end Book
