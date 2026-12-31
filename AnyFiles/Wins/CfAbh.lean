import Further.Listed

open Solve

namespace AnyFiles

/-- The solver alone finds no win here. With a list it does. -/
def list_cf_abh : Batch := ⟨plan 4 7 3 center, "cf", "abh:1001"⟩

theorem list_cf_abh_won : ∀ c ∈ list_cf_abh.claims, c.Won :=
  Batch.won_of_list (tasks := 4) (men := include_str "../../lists/wins/cf-abh-men.txt") (text := include_str "../../lists/wins/cf-abh.txt") (by native_decide)

end AnyFiles
