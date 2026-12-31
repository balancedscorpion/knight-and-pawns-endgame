import Solver.Sound
import Solver.Order

/-!
# One line for any placement of the pawns

`wins` solves everything that can come up from the given positions, and looks whether White wins all of them.
`wins_true`: if it says yes, it's true, whatever plan it was given.
-/

namespace Solve

variable {memo : Memo}

theorem solveLayer_true (T : memo.True) (tasks : Nat) (posts : List Square) (l : List Men) : (solveLayer tasks posts memo l).True := by
  unfold solveLayer
  refine foldl_inv (P := Memo.True) _ _ (fun M t ht hM => ?_) T
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 ht
  refine foldl_inv (P := Memo.True) _ _ (fun M r hr hM => ?_) hM
  obtain ⟨m, _, rfl⟩ := List.mem_map.1 hr
  have := solveOne_true T posts m
  exact insert_true hM this.1 this.2

theorem forget_true (T : memo.True) (asked : Std.HashSet Men) (l : List Men) : (forget asked memo l).True :=
  foldl_inv (P := Memo.True) _ _ (fun _ m _ hM => by
    by_cases h : asked.contains m = true
    · rw [ite_eq_left h]; exact hM
    · rw [ite_eq_right h]; exact erase_true hM) T

theorem solveLayers_true (tasks : Nat) (posts : List Square) (asked : Std.HashSet Men) (low : Nat) : ∀ (l old : List (Nat × List Men)) (memo : Memo), memo.True → (solveLayers tasks posts asked low old l memo).True
  | [], _, _, T => by rw [solveLayers]; exact T
  | (p, l) :: rest, old, memo, T => by
    rw [solveLayers]
    exact solveLayers_true tasks posts asked low rest _ _ (foldl_inv (P := Memo.True) _ _ (fun _ _ _ hM => forget_true hM _ _) (solveLayer_true T tasks posts l))

theorem solve_true (tasks : Nat) (P : Plan) (start : List Men) : (solve tasks P start).True := solveLayers_true _ _ _ _ _ _ _ empty_true

/-- White's king on `K`, Black's on `k`, White's third man on `X`, and the men that stand still. White is to move. -/
structure Start where
  men : Men
  K : Square
  k : Square
  X : Square

def Start.pos (s : Start) : Position := ⟨s.men.board s.K s.k s.X, .white, none⟩

/-- Does the memo say that White wins all of these? -/
def Memo.says (memo : Memo) (l : List Start) : Bool := l.all fun s => mem (rd (memo.w s.men) (idx s.K s.k)) s.X

theorem says_true (memo : Memo) (T : memo.True) (l : List Start) (h : memo.says l = true) (s : Start) (hs : s ∈ l) : Wins .white (⟨s.pos, 0⟩ : Clocked) :=
  (T.w (m := s.men) (K := s.K) (k := s.k) (X := s.X) (List.all_eq_true.1 h s hs)).2

/-- Does White win all of these? -/
def wins (tasks : Nat) (P : Plan) (l : List Start) : Bool := (solve tasks P (l.map (·.men))).says l

/-- **Theorem 9.** If the solver says that White wins, White wins, although the 50-move rule is played. -/
theorem wins_true (tasks : Nat) (P : Plan) (l : List Start) : wins tasks P l = true → ∀ s ∈ l, Wins .white (⟨s.pos, 0⟩ : Clocked) :=
  says_true _ (solve_true ..) l

end Solve
