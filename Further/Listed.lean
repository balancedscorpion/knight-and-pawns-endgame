import Further.Lists
import Solver.Place

/-!
# Lists for formations

Theorem 12 for the starting formations: where the solver alone finds no win, a list of moves shows one.
-/

open Solve

namespace Claim

/-- Theorem 12 for formations. -/
theorem won_of_list {tasks : Nat} {P : Plan} {men text : String} {l : List Claim} (h : listWins tasks P men text (l.map Claim.start) = true) : ∀ c ∈ l, c.Won := by
  intro c hc
  have := listWins_true h c.start (List.mem_map.2 ⟨c, hc, rfl⟩)
  rwa [Claim.start_pos] at this

end Claim

/-- The same for a batch: White wins from all its formations. -/
theorem Batch.won_of_list {B : Batch} {tasks : Nat} {men text : String} (h : listWins tasks B.plan men text (B.claims.map Claim.start) = true) :
    ∀ c ∈ B.claims, c.Won := Claim.won_of_list h

