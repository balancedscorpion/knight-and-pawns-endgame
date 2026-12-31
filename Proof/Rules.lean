import Proof.Game

/-!
# The rules of chess

This file says what the theorems are about, so it is the one to read closely.
Everything is here for both sides: all six kinds of men, a pawn's double step, taking in passing,
promotion to queen, rook, bishop or knight, check, checkmate and stalemate.

Two rules are left out:
* Castling needs a king and a rook that haven't moved yet. The positions of the general theorem have no rook to start with.
  In other positions the theorems are only about chess if nobody can castle any more, or if castling makes no difference.
* Draws by repetition and by the 50-move rule can't get in the way of the wins that are proven here:
  they take 50 moves at most, and no position comes up twice on the way, because the number of moves left keeps falling.
-/

inductive Kind | pawn | knight | bishop | rook | queen | king
  deriving DecidableEq, Repr, Inhabited

structure Man where
  side : Side
  kind : Kind
  deriving DecidableEq, Repr, Inhabited

/-- The squares, from White's side: a1 = 0, b1 = 1, …, h1 = 7, a2 = 8, …, h8 = 63. -/
abbrev Square := Fin 64

namespace Square

/-- 0 … 7 for the files a … h. -/
def file (s : Square) : Nat := s.val % 8
/-- 0 … 7 for the ranks 1 … 8. -/
def rank (s : Square) : Nat := s.val / 8

def all : List Square := List.finRange 64

/-- The square `d.1` files to the right and `d.2` ranks up, if there is one. -/
def step (s : Square) (d : Int × Int) : Option Square :=
  let f := s.file + d.1
  let r := s.rank + d.2
  if h : 0 ≤ f ∧ f < 8 ∧ 0 ≤ r ∧ r < 8 then some ⟨(8 * r + f).toNat, by omega⟩ else none

end Square

abbrev Board := Vector (Option Man) 64

structure Position where
  board  : Board
  turn   : Side
  /-- The square a pawn has just jumped over, if a pawn of the side to move could take it there. -/
  jumped : Option Square
  deriving DecidableEq

/-! ## How the men move -/

def straight : List (Int × Int) := [(0, 1), (0, -1), (1, 0), (-1, 0)]
def diagonal : List (Int × Int) := [(1, 1), (1, -1), (-1, 1), (-1, -1)]
def around   : List (Int × Int) := straight ++ diagonal
def leaps    : List (Int × Int) := [(1, 2), (2, 1), (2, -1), (1, -2), (-1, -2), (-2, -1), (-2, 1), (-1, 2)]

/-- Forward for White is up the board, for Black it is down. -/
def Side.forward : Side → Int
  | .white => 1
  | .black => -1

/-- The rank a side's pawns start on. -/
def Side.home : Side → Nat
  | .white => 1
  | .black => 6

/-- The squares from `s` on in direction `d`, up to and including the first one with a man on it (`n` squares at most). -/
def Board.line (b : Board) (d : Int × Int) : Nat → Square → List Square
  | 0, _ => []
  | n + 1, s =>
    match s.step d with
    | none => []
    | some t => t :: (if b[t] = none then b.line d n t else [])

/-- The squares that a man on `s` attacks. -/
def Board.attacks (b : Board) (m : Man) (s : Square) : List Square :=
  match m.kind with
  | .pawn   => [(-1, m.side.forward), (1, m.side.forward)].filterMap s.step
  | .knight => leaps.filterMap s.step
  | .king   => around.filterMap s.step
  | .rook   => straight.flatMap fun d => b.line d 7 s
  | .bishop => diagonal.flatMap fun d => b.line d 7 s
  | .queen  => around.flatMap fun d => b.line d 7 s

/-- Does a man of side `c` attack the square `t`? -/
def Board.attacked (b : Board) (c : Side) (t : Square) : Bool :=
  Square.all.any fun s =>
    match b[s] with
    | none => false
    | some m => m.side = c && (b.attacks m s).contains t

/-- Is the king of side `c` attacked? -/
def Board.inCheck (b : Board) (c : Side) : Bool :=
  Square.all.any fun s => b[s] = some ⟨c, .king⟩ && b.attacked c.other s

structure Move where
  start  : Square
  goal   : Square
  /-- Who stands on `goal` afterwards: the man that moved, or what a pawn has become. -/
  man    : Man
  /-- Where a pawn is taken in passing. -/
  passed : Option Square := none
  /-- The square a pawn jumps over with a double step. -/
  over   : Option Square := none
  deriving Repr

namespace Position

/-- A pawn of the side to move goes from `s` to `t`. On the last rank it becomes something else. -/
def arrive (p : Position) (s t : Square) : List Move :=
  if t.rank = 0 ∨ t.rank = 7 then [Kind.queen, .rook, .bishop, .knight].map fun k => { start := s, goal := t, man := ⟨p.turn, k⟩ }
  else [{ start := s, goal := t, man := ⟨p.turn, .pawn⟩ }]

/-- A pawn steps to a free square ahead, from its home rank also two squares, and takes diagonally, also in passing. -/
def pawnMoves (p : Position) (s : Square) : List Move :=
  let pawn : Man := ⟨p.turn, .pawn⟩
  let ahead :=
    match s.step (0, p.turn.forward) with
    | none => []
    | some t =>
      if p.board[t] = none then
        p.arrive s t ++
          (if s.rank = p.turn.home then
            match s.step (0, 2 * p.turn.forward) with
            | none => []
            | some u => if p.board[u] = none then [{ start := s, goal := u, man := pawn, over := some t }] else []
          else [])
      else []
  let takes := (p.board.attacks pawn s).flatMap fun t =>
    match p.board[t] with
    | some m => if m.side = p.turn then [] else p.arrive s t
    | none => if p.jumped = some t then [{ start := s, goal := t, man := pawn, passed := t.step (0, -p.turn.forward) }] else []
  ahead ++ takes

/-- All moves by the way the men move. Whether the own king is left in check is looked at in `result`. -/
def tries (p : Position) : List Move :=
  Square.all.flatMap fun s =>
    match p.board[s] with
    | none => []
    | some m =>
      if m.side ≠ p.turn then []
      else if m.kind = .pawn then p.pawnMoves s
      else (p.board.attacks m s).filterMap fun t =>
        match p.board[t] with
        | none => some { start := s, goal := t, man := m }
        | some x => if x.side = p.turn then none else some { start := s, goal := t, man := m }

/-- The board after a move, and the other side to move. -/
def play (p : Position) (m : Move) : Position :=
  let b := p.board.set m.start none
  let b := match m.passed with
    | none => b
    | some s => b.set s none
  let b := b.set m.goal (some m.man)
  let foe : Man := ⟨p.turn.other, .pawn⟩
  { board := b
    turn := p.turn.other
    jumped := m.over.filter fun t => Square.all.any fun s => b[s] = some foe && (b.attacks foe s).contains t }

/-- What a move leads to, if it is legal: it may not leave the own king in check. -/
def result (p : Position) (m : Move) : Option Position :=
  let q := p.play m
  if q.board.inCheck p.turn then none else some q

/-- The positions that the legal moves lead to. -/
def moves (p : Position) : List Position := p.tries.filterMap p.result

end Position

instance : Game Position where
  turn := Position.turn
  moves := Position.moves
  check p := p.board.inCheck p.turn

/-! ## Writing positions down -/

def Man.ofChar : Char → Option Man
  | 'K' => some ⟨.white, .king⟩   | 'k' => some ⟨.black, .king⟩
  | 'Q' => some ⟨.white, .queen⟩  | 'q' => some ⟨.black, .queen⟩
  | 'R' => some ⟨.white, .rook⟩   | 'r' => some ⟨.black, .rook⟩
  | 'B' => some ⟨.white, .bishop⟩ | 'b' => some ⟨.black, .bishop⟩
  | 'N' => some ⟨.white, .knight⟩ | 'n' => some ⟨.black, .knight⟩
  | 'P' => some ⟨.white, .pawn⟩   | 'p' => some ⟨.black, .pawn⟩
  | _ => none

/-- A position from a picture of the board: eight rows of eight signs, Black's side on top.
    Capital letters are White's men, small ones Black's. -/
def Position.ofRows (turn : Side) (rows : List String) : Position where
  board := Vector.ofFn fun (s : Square) => (rows[7 - s.rank]?.bind fun r => r.toList[s.file]?).bind Man.ofChar
  turn := turn
  jumped := none
