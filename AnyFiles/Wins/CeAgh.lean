import Further.Listed

open Solve

namespace AnyFiles

/-- The solver alone finds no win here. With a list it does. -/
def list_ce_agh : Batch := ⟨plan 4 7 3 center, "ce", "agh:1111"⟩

theorem list_ce_agh_won : ∀ c ∈ list_ce_agh.claims, c.Won :=
  Batch.won_of_list (tasks := 4) (men := include_str "../../lists/wins/ce-agh-men.txt") (text := include_str "../../lists/wins/ce-agh.txt") (by native_decide)

end AnyFiles
