import Further.Listed

open Solve

namespace AnyFiles

/-- The solver alone finds no win here. With a list it does. -/
def list_cd_abh : Batch := ⟨plan 4 7 3 center, "cd", "abh:1011"⟩

theorem list_cd_abh_won : ∀ c ∈ list_cd_abh.claims, c.Won :=
  Batch.won_of_list (tasks := 4) (men := include_str "../../lists/wins/cd-abh-men.txt") (text := include_str "../../lists/wins/cd-abh.txt") (by native_decide)

end AnyFiles
