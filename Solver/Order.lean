import Solver.Program

/-! # In which order the structures are solved -/

namespace Solve

def count (b : UInt64) : Nat := (squares b).length

/-- How far a structure is: what it leads to always has a larger number. -/
def progress (m : Men) : Nat :=
  (if m.queen then 10000 else 0) + 100 * (20 - count m.W - count m.B - count m.S) + ((squares m.W).map (·.rank)).sum + ((squares m.B).map (7 - ·.rank)).sum

/-- What White allows himself. The less it is, the faster it goes. -/
structure Plan where
  /-- May a white pawn step ahead, if the pawns then stand like this? -/
  step : Men → Bool
  /-- May a pawn become a queen in this structure? -/
  crown : Men → Bool
  /-- Where White's knight may stand then. -/
  posts : List Square
  /-- Does White look at what happens when a pawn takes his third man? If not, he just counts that as a failure. -/
  loss : Bool := false

def Plan.next (P : Plan) (m : Men) : List Men :=
  let men := m.occ
  let taken := (squares men).map m.without
  let black := (squares m.B).flatMap fun s =>
    (match s.step (0, -1) with
      | none => []
      | some t => if t.rank = 0 ∨ mem men t = true then [] else m.moveB s t :: (if s.rank = 6 then match s.step (0, -2) with
        | none => []
        | some u => if mem men u = true then [] else [m.moveB s u] else [])) ++
    ((aheadB s).filter fun t => t.rank ≠ 0 && (mem (m.W ||| m.S) t || P.loss && !mem m.B t)).map fun t => (m.without t).moveB s t
  let white := (squares m.W).flatMap fun s =>
    (((aheadW s).filter fun t => mem m.B t && t.rank ≠ 7).map fun t => (m.without t).moveW s t) ++
    (match s.step (0, 1) with
      | none => []
      | some t => if mem men t = true then [] else
        if t.rank = 7 then if m.queen = true ∨ m.S ≠ 0 ∨ P.crown m = false then [] else m.crown s 0 :: (P.posts.filter fun n => !mem men n && n ≠ t).map fun n => m.crown s (single n)
        else (if P.step (m.moveW s t) then [m.moveW s t] else []) ++
          (if s.rank = 1 ∧ mem (threat m) t = false then match s.step (0, 2) with
            | none => []
            | some u => if mem men u = true ∨ P.step (m.moveW s u) = false then [] else [m.moveW s u]
          else []))
  (taken ++ black ++ white).filter fun m => m.W ≠ 0 ∨ m.queen = true

/-- Everything that can come up, the last first, together with its number. -/
partial def Plan.layers (P : Plan) (start : List Men) : List (Nat × List Men) :=
  let rec go (seen : Std.HashMap Men Unit) (by_ : Std.HashMap Nat (List Men)) : List Men → Std.HashMap Nat (List Men)
    | [] => by_
    | m :: l => if seen.contains m then go seen by_ l else
      let p := progress m
      go (seen.insert m ()) (by_.insert p (m :: by_.getD p [])) (P.next m ++ l)
  (go {} {} start).toList.mergeSort fun a b => a.1 ≥ b.1

def parts {α : Type} (n : Nat) (l : List α) : List (List α) :=
  let a := l.toArray
  (List.range n).map fun k => ((Array.range ((a.size + n - 1 - k) / n)).filterMap fun i => a[i * n + k]?).toList

def solveLayer (tasks : Nat) (posts : List Square) (memo : Memo) (l : List Men) : Memo :=
  let ts := (parts tasks l).map fun p => Task.spawn fun _ => p.map fun m => (m, solveOne memo posts m)
  ts.foldl (fun memo t => t.get.foldl (fun memo (m, r) => memo.insert m r) memo) memo

/-- Forget these, except for those that were asked for. -/
def forget (asked : Std.HashSet Men) (memo : Memo) (l : List Men) : Memo := l.foldl (fun memo m => if asked.contains m then memo else memo.erase m) memo

/-- One layer after the other. What isn't needed any more is forgotten (`low` is the smallest number there is). -/
def solveLayers (tasks : Nat) (posts : List Square) (asked : Std.HashSet Men) (low : Nat) : List (Nat × List Men) → List (Nat × List Men) → Memo → Memo
  | _, [], memo => memo
  | old, (p, l) :: rest, memo =>
    let memo := solveLayer tasks posts memo l
    let past := fun (d : Nat × List Men) => p < 10000 && (let x := if d.1 ≥ 10000 then d.1 - 10000 else d.1; x > p + 101 || (d.1 < low + 60 && x > p + 2))
    let memo := (old.filter past).foldl (fun memo d => forget asked memo d.2) memo
    solveLayers tasks posts asked low ((p, l) :: old.filter fun d => !past d) rest memo

def solve (tasks : Nat) (P : Plan) (start : List Men) : Memo :=
  let ls := P.layers start
  solveLayers tasks P.posts (.ofList start) ((ls.getLast?.map (·.1)).getD 0) [] ls {}

end Solve
