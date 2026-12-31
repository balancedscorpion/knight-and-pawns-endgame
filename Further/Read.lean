import Further.Run
import Further.Flip
import Solver.Place

/-!
# The lists of tables

A list says which tables are made in each round and how long each of them stays on the shelf. `holds text l`: run through the list,
and look at the end whether the tables claim all of the scenes `l`. Theorem 16: then nobody wins them, that is, White doesn't,
and with the colors swapped Black doesn't.

One sign for each number (`numbers`): `#` is 0. For each table: White's two men and Black's man (0 none, 1 knight, 2 bishop, 3 rook, 4 queen), White's pawns,
Black's pawns, and for how many rounds each half is needed (`Pen.time`): with Black to move, with White to move. If both sides have men and White has two,
the same two numbers once more, for how long each half is needed as a whole and not only for new men (`Shelf.Cut`). If White has at most one man, the squares of Black's king. 200 ends a round.
-/

namespace Solve

namespace Read

/-- What is read next, and where. -/
structure Pen where
  data : ByteArray
  i : Nat := 0

def Pen.num (p : Pen) : Nat × Pen := ((p.data.get! p.i).toNat, { p with i := p.i + 1 })
def Pen.nums : Nat → Pen → List Nat × Pen
  | 0, p => ([], p)
  | n + 1, p => let (a, p) := p.num; let (l, p) := p.nums n; (a :: l, p)
/-- A number of rounds. From 200 on there is a second sign; 255: to the end. -/
def Pen.time (p : Pen) : Option Nat × Pen :=
  let (n, p) := p.num
  if n = 255 then (none, p) else if n < 200 then (some n, p) else let (m, p) := p.num; (some ((n - 199) * 200 + m), p)
/-- Squares: how many, and which ones. -/
def Pen.set (p : Pen) : UInt64 × Pen := let (n, p) := p.num; let (l, p) := p.nums n; (l.foldl (fun w s => w ||| single (square s)) 0, p)
/-- The same, but 100 and more stand for all squares except these. -/
def Pen.few (p : Pen) : UInt64 × Pen :=
  let (n, p) := p.num
  let (l, p) := p.nums (if n < 100 then n else n - 100)
  let w := l.foldl (fun w s => w ||| single (square s)) 0
  (if n < 100 then w else ~~~w, p)

def rounds (text : String) : List Shelf.Round := Id.run do
  let mut p : Pen := ⟨numbers text, 0⟩
  let mut all : Array Shelf.Round := #[]
  let mut now : Shelf.Round := ⟨[], [], [], [], []⟩
  let mut cuts : Std.HashMap Nat (List Shelf.Cut) := {}
  let mut ends : Std.HashMap Nat (List Key) := {}
  let mut r := 0
  while p.i < p.data.size do
    let (x, q) := p.num
    if x = 200 then
      all := all.push { now with tabs := now.tabs.reverse, duos := now.duos.reverse, waits := now.waits.reverse, cuts := cuts.getD r [], drop := ends.getD r [] }
      now := ⟨[], [], [], [], []⟩
      r := r + 1
      p := q
    else
      let (y, q) := q.num; let (z, q) := q.num; let (V, q) := q.set; let (O, q) := q.set; let (b, q) := q.time; let (w, q) := q.time
      let kind (n : Nat) : Kind := Make.kinds.getD n .pawn
      let m : Key := ⟨kind x, kind y, kind z, V, O⟩
      /- the table goes when both halves do -/
      let last := b.bind fun b => w.map (max b)
      if let some l := last then ends := ends.insert (r + l) (m :: ends.getD (r + l) [])
      for (n, black) in [(b, true), (w, false)] do
        if let some n := n then if last ≠ some n then cuts := cuts.insert (r + n) (⟨m, black, true⟩ :: cuts.getD (r + n) [])
      if y = 0 then
        let (ks, q) := q.few
        now := { now with tabs := (m, squares ks) :: now.tabs }
        p := q
      else if z = 0 then
        now := { now with waits := m :: now.waits }
        p := q
      else
        let (b', q) := q.time; let (w', q) := q.time
        for (n, whole, black) in [(b, b', true), (w, w', false)] do
          if let some l := whole then if n ≠ some l then cuts := cuts.insert (r + l) (⟨m, black, false⟩ :: cuts.getD (r + l) [])
        now := { now with duos := m :: now.duos }
        p := q
  return all.toList

end Read

/-! ## What follows for a position -/

/-- The board with this scene. -/
def Scene.board (c : Scene) : Board := Vector.ofFn c.man

theorem Scene.board_on (c : Scene) : c.On c.board := fun s => by simp [Scene.board]

/-- Is everybody on a square of his own? -/
def Scene.fits (c : Scene) : Bool :=
  decide (c.K ≠ c.k) && (!mem c.V c.K && !mem c.O c.K) && (!mem c.V c.k && !mem c.O c.k) &&
  (decide (c.x = .pawn) || (decide (c.X ≠ c.K) && decide (c.X ≠ c.k) && !mem c.V c.X && !mem c.O c.X)) &&
  (decide (c.y = .pawn) || (decide (c.Y ≠ c.K) && decide (c.Y ≠ c.k) && !mem c.V c.Y && !mem c.O c.Y && (decide (c.x = .pawn) || decide (c.X ≠ c.Y)))) &&
  (decide (c.z = .pawn) || (decide (c.q ≠ c.K) && decide (c.q ≠ c.k) && !mem c.V c.q && !mem c.O c.q && (decide (c.x = .pawn) || decide (c.q ≠ c.X)) &&
    (decide (c.y = .pawn) || decide (c.q ≠ c.Y)))) &&
  (Square.all.all fun s => !mem c.V s || !mem c.O s) && (decide (c.x ≠ .king) && decide (c.y ≠ .king) && decide (c.z ≠ .king))

theorem Scene.fits_spec {c : Scene} (h : c.fits = true) : c.Fits := by
  simp only [Scene.fits, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  constructor
  · exact h1
  · exact h2
  · exact h3
  · intro a; obtain ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩ := h4.resolve_left a; exact ⟨b1, b2, b3, b4⟩
  · intro a; obtain ⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, _⟩ := h5.resolve_left a; exact ⟨b1, b2, b3, b4⟩
  · intro a a'; exact (h5.resolve_left a').2.resolve_left a
  · intro a; obtain ⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, _⟩, _⟩ := h6.resolve_left a; exact ⟨b1, b2, b3, b4⟩
  · intro a a'; exact (h6.resolve_left a).1.2.resolve_left a'
  · intro a a'; exact (h6.resolve_left a).2.resolve_left a'
  · intro s hs; exact (h7 s (Square.mem_all s)).resolve_left (by simp [hs])
  · exact ⟨h8.1.1, h8.1.2, h8.2⟩

/-- `c`, with White or Black to move. -/
def Scene.position (c : Scene) (turn : Side) : Position := ⟨c.board, turn, none⟩

namespace Shelf

/-- Do the tables claim this scene? -/
def claimed (A : Shelf) (c : Scene) (turn : Side) : Bool :=
  c.fits && !c.board.inCheck turn.other && match turn with
    | .white => A.claims.W c
    | .black => A.claims.B c

theorem claimed_spec {A : Shelf} {c : Scene} {turn : Side} (h : A.claimed c turn = true) : A.claims.Calm (c.position turn) ∨ A.claims.Start (c.position turn) := by
  simp only [claimed, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨f, quiet⟩, h⟩ := h
  have f := Scene.fits_spec f
  cases turn with
  | white => exact Or.inl ⟨rfl, rfl, quiet, c, c.board_on, f, Or.inr h⟩
  | black => exact Or.inr ⟨rfl, quiet, rfl, c, c.board_on, f, h⟩

/-- Run through the list. Do the tables claim all of these scenes at the end? -/
def holds (text : String) (l : List (Scene × Side)) : Bool := match run (Read.rounds text) empty with
  | none => false
  | some A => l.all fun e => A.claimed e.1 e.2

/-- **Theorem 16.** Then White doesn't win any of them. -/
theorem holds_true {text : String} {l : List (Scene × Side)} (h : holds text l = true) : ∀ e ∈ l, ¬ Wins .white (e.1.position e.2) := by
  intro e he
  unfold holds at h
  split at h
  · cases h
  · rename_i A hA
    exact run_holds hA (claimed_spec (List.all_eq_true.1 h e he))

/-- With the colors swapped: Black doesn't win. -/
theorem holds_flip {text : String} {l : List (Scene × Side)} (h : holds text l = true) : ∀ e ∈ l, ¬ Wins .black (e.1.position e.2).flip := by
  intro e he w
  exact holds_true h e he (wins_flip (c := .white).1 w)

/-- Two runs, one for each side, prove a draw. -/
theorem drawn_of {t u : String} {l l' : List (Scene × Side)} (h : holds t l = true) (h' : holds u l' = true) {p : Position} {c d : Scene}
    (hc : (c, .white) ∈ l) (hd : (d, .black) ∈ l') (e : c.position .white = p) (e' : (d.position .black).flip = p) : Drawn p :=
  ⟨by have := holds_true h _ hc; rwa [e] at this, by have := holds_flip h' _ hd; rwa [e'] at this⟩

end Shelf

/-- Two kings, White's knight on `N`, his pawns on the files `w` of rank 2 and Black's on the files `b` of rank 7. -/
def sceneOf (K N k : Square) (w b : List (Fin 8)) : Scene where
  x := .knight
  y := .pawn
  z := .pawn
  V := w.foldl (fun a f => a ||| single (square (8 + f.val))) 0
  O := b.foldl (fun a f => a ||| single (square (48 + f.val))) 0
  K := K
  k := k
  X := N
  Y := K
  q := K

/-- The same with the colors swapped: White is Black now, and his knight is Black's man. -/
def flipOf (K N k : Square) (w b : List (Fin 8)) : Scene where
  x := .pawn
  y := .pawn
  z := .knight
  V := b.foldl (fun a f => a ||| single (square (8 + f.val))) 0
  O := w.foldl (fun a f => a ||| single (square (48 + f.val))) 0
  K := k.flip
  k := K.flip
  X := k.flip
  Y := k.flip
  q := N.flip

end Solve
