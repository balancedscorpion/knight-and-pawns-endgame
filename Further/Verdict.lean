import Further.Listed
import Further.Halves

/-!
# Won or drawn

Three ways lead to a result for a formation: the solver (Theorem 9), a list where the solver alone finds nothing (Theorem 12), and two runs
that show a draw (Theorem 17). Here they are put together: every formation is won for White, or it's one of the draws.
-/

open Solve

namespace Claim

theorem pos_zero (w b : List (Fin 8)) : pos (w, b, 0) = home g1 w b := rfl
theorem pos_one (w b : List (Fin 8)) : pos (w, b, 1) = home b1 w b := rfl
theorem pos_two (w b : List (Fin 8)) : pos (w, b, 2) = home' b1 w b := rfl
theorem pos_three (w b : List (Fin 8)) : pos (w, b, 3) = home' g1 w b := rfl

theorem drawn_g1 {w b : List (Fin 8)} (h : Drawn (pos (otherSide w, otherSide b, 2))) : Drawn (home g1 w b) := by
  rw [(home_mirror w b).1, drawn_mirror, ← pos_two]; exact h

theorem drawn_b1 {w b : List (Fin 8)} (h : Drawn (pos (otherSide w, otherSide b, 3))) : Drawn (home b1 w b) := by
  rw [(home_mirror w b).2, drawn_mirror, ← pos_three]; exact h

end Claim

/-- `"ac-abh"`: White's pawns on a2 and c2, Black's on a7, b7 and h7. -/
def formations (s : String) : List Formation := (s.splitOn " ").map fun f => match f.splitOn "-" with
  | [w, b] => (filesOf w, filesOf b)
  | _ => ([], [])

/-- The draws with the knight on g1. -/
def drawsG1 : List Formation := formations "ac-abh ac-bch df-aeh"
/-- The draws with the knight on b1. -/
def drawsB1 : List Formation := formations "ce-adh fh-agh"

/-- With the 50-move rule a draw is still a draw. -/
theorem Clocked.drawn {p : Position} {n : Nat} (h : Drawn p) : Drawn (⟨p, n⟩ : Clocked) :=
  ⟨fun w => h.1 (Clocked.wins (p := ⟨p, n⟩) w), fun w => h.2 (Clocked.wins (p := ⟨p, n⟩) w)⟩

/-- Is there a proof for each of these draws, for itself or for its mirror image? -/
def covered (drawn : List Claim) (drawsG1 drawsB1 : List Formation) : Bool :=
  (drawsG1.all fun (w, b) => drawn.contains (w, b, 0) || drawn.contains (otherSide w, otherSide b, 2)) &&
  (drawsB1.all fun (w, b) => drawn.contains (w, b, 1) || drawn.contains (otherSide w, otherSide b, 3))

theorem drawn_of_covered {drawn : List Claim} {drawsG1 drawsB1 : List Formation} (all : ∀ c ∈ drawn, Drawn c.pos) (h : covered drawn drawsG1 drawsB1 = true) :
    (∀ w b, (w, b) ∈ drawsG1 → Drawn (home g1 w b)) ∧ (∀ w b, (w, b) ∈ drawsB1 → Drawn (home b1 w b)) := by
  rw [covered, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  refine ⟨fun w b hf => ?_, fun w b hf => ?_⟩
  · have e := h.1 _ hf
    rw [Bool.or_eq_true] at e
    rcases e with m | m
    · have := all _ (List.contains_iff_mem.1 m); rw [Claim.pos_zero] at this; exact this
    · exact Claim.drawn_g1 (all _ (List.contains_iff_mem.1 m))
  · have e := h.2 _ hf
    rw [Bool.or_eq_true] at e
    rcases e with m | m
    · have := all _ (List.contains_iff_mem.1 m); rw [Claim.pos_one] at this; exact this
    · exact Claim.drawn_b1 (all _ (List.contains_iff_mem.1 m))

/-- **Theorem 18.** If every formation is among the claims, or is one of the draws, this is the result of every formation. -/
theorem verdicts {claims drawn : List Claim} {drawsG1 drawsB1 : List Formation} (won : ∀ c ∈ claims, c.Won) (even : ∀ c ∈ drawn, Drawn c.pos)
    (h : complete claims drawsG1 drawsB1 = true) (e : covered drawn drawsG1 drawsB1 = true)
    {w b : List (Fin 8)} (hw : w.Sublist (List.finRange 8)) (two : w.length = 2) (hb : b.Sublist (List.finRange 8)) (three : b.length ≤ 3) :
    (if (w, b) ∈ drawsG1 then Drawn (home g1 w b) else Wins .white (⟨home g1 w b, 0⟩ : Clocked)) ∧
    (if (w, b) ∈ drawsB1 then Drawn (home b1 w b) else Wins .white (⟨home b1 w b, 0⟩ : Clocked)) := by
  have W := won_of_complete won h hw two hb three
  have D := drawn_of_covered even e
  constructor
  · by_cases m : (w, b) ∈ drawsG1
    · rw [ite_eq_left m]; exact D.1 _ _ m
    · rw [ite_eq_right m]; exact W.1 m
  · by_cases m : (w, b) ∈ drawsB1
    · rw [ite_eq_left m]; exact D.2 _ _ m
    · rw [ite_eq_right m]; exact W.2 m
