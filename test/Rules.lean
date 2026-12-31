import Solver.Clock

/-! `lake exe rules` compares the rules of chess in `Proof/Rules.lean`, and the 50-move rule in `Solver/Clock.lean`, with another chess program.

`test/positions.txt` has 100 positions with all kinds of men, promotions and taking in passing, and how many games of
three half-moves the program python-chess counts from each of them. `test/clocks.txt` has the same for games that start when the last capture or
pawn move was 97, 98 or 99 half-moves ago. The numbers have to be the same. -/

def games : Nat → Position → Nat
  | 0, _ => 1
  | 1, p => p.moves.length
  | n + 1, p => p.moves.foldl (fun a q => a + games n q) 0

/-- A position in the usual notation (FEN): the men, the side to move, and the square for taking in passing. -/
def ofFen (fen : String) : Position :=
  let part := (fen.splitOn " ").toArray
  let rows := (part[0]!.splitOn "/").map fun r =>
    String.join (r.toList.map fun c => if c.isDigit then String.ofList (List.replicate (c.toNat - 48) '.') else c.toString)
  let p := Position.ofRows (if part[1]! = "w" then .white else .black) rows
  match part[3]!.toList with
  | [file, rank] =>
    let s := (file.toNat - 97) + 8 * (rank.toNat - 49)
    { p with jumped := if h : s < 64 then some ⟨s, h⟩ else none }
  | _ => p

/-- The same with the 50-move rule: a game stops when the clock reaches 100 half-moves. -/
def clockedGames : Nat → Clocked → Nat
  | 0, _ => 1
  | n + 1, p => (Game.moves p).foldl (fun a q => a + clockedGames n q) 0

/-- Counts for every line of a file, and says where the numbers aren't the same. -/
def compare (file what : String) (count : Position → List Nat) : IO Bool := do
  let lines := (← IO.FS.lines file).toList.filter (·.length > 5)
  let tasks := lines.map fun l => Task.spawn fun _ =>
    let parts := l.splitOn "\t"
    let fen := parts.getLast!
    (fen, parts.dropLast.map String.toNat!, count (ofFen fen))
  let mut total := 0
  let mut wrong := 0
  for t in tasks do
    let (fen, want, have_) := t.get
    total := total + have_.sum
    unless want = have_ do
      wrong := wrong + 1
      IO.println s!"{fen}: {have_} instead of {want}"
  IO.println s!"{lines.length} positions, {total} games of three half-moves{what}, {wrong} positions with a different number"
  return wrong = 0

def main : IO UInt32 := do
  let a ← compare "test/positions.txt" "" fun p => [games 3 p]
  let b ← compare "test/clocks.txt" " with the clock at 97, 98 and 99" fun p => [97, 98, 99].map fun c => clockedGames 3 ⟨p, c⟩
  return if a && b then 0 else 1
