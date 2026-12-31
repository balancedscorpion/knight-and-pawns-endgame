import Further.Verdict

/-! `lake exe ask "4k3/2ppp3/8/8/8/8/3PP3/4K1N1 w - - 0 1"` asks the solver whether it can prove that White wins.
White may have a king, a knight and up to two pawns, Black a king and pawns. White is to move. If the answer is yes, it prints the theorem for Lean.
The starting formations of `AnyFiles.lean` are all settled there, the five draws, too. -/

open Solve

/-- The board of a position in the usual notation (FEN), as eight rows of eight signs. -/
def rowsOf (fen : String) : List String :=
  (((fen.splitOn " ").headD "").splitOn "/").map fun r => String.join (r.toList.map fun c => if c.isDigit then String.ofList (List.replicate (c.toNat - 48) '.') else c.toString)

/-- The plans, the quickest first. -/
def plans : List (Nat × Nat × Nat) := [(1, 2, 0), (2, 2, 1), (2, 4, 2), (3, 4, 2), (4, 7, 2), (4, 7, 3)]

/-- Is it one of the formations of `AnyFiles.lean`? If it is: is it a draw? -/
def formation (p : Position) : Option Bool :=
  (twoFiles.flatMap fun w => threeFiles.map fun b => (w, b)).findSome? fun (w, b) =>
    if home g1 w b = p then some (drawsG1.contains (w, b)) else if home b1 w b = p then some (drawsB1.contains (w, b)) else none

def main : List String → IO UInt32
  | [fen] => do
    let rows := rowsOf fen
    let p := Position.ofRows .white rows
    let (K, N, W, k, B) := p.squares
    if rows.length ≠ 8 || rows.any (·.length ≠ 8) || (fen.splitOn " ")[1]?.getD "w" ≠ "w" || place K N W k B ≠ p then
      IO.println "I can only answer if White is to move and has a king, a knight and pawns, and Black has a king and pawns."
      return 1
    if let some draw := formation p then
      IO.println (if draw then "A draw, whatever either side tries: `five_draws` in AnyFiles.lean."
        else "White wins, also with the 50-move rule: `any_files` in AnyFiles.lean.")
      return 0
    for (wait, high, most) in plans do
      if whiteWins (plan wait high most center) p then
        IO.println s!"White wins, also with the 50-move rule. In Lean:\n"
        IO.println ("def mine : Position := .ofRows .white\n  [ " ++ ",\n    ".intercalate (rows.map fun r => s!"\"{r}\"") ++ " ]\n")
        IO.println s!"theorem mine_won : Wins .white (⟨mine, 0⟩ : Clocked) := wins_of_whiteWins (plan {wait} {high} {most} center) mine (by native_decide)"
        return 0
    IO.println "No win found. That doesn't mean that there is none."
    return 0
  | _ => do
    IO.println "lake exe ask \"4k3/2ppp3/8/8/8/8/3PP3/4K1N1 w - - 0 1\""
    return 1
