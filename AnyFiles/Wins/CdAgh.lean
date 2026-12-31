import Further.Listed

open Solve

namespace AnyFiles

/-- The solver alone finds no win here. With a list it does. -/
def list_cd_agh : Batch := ⟨plan 4 7 3 center, "cd", "agh:1111"⟩

theorem list_cd_agh_won : ∀ c ∈ list_cd_agh.claims, c.Won :=
  Batch.won_of_list (tasks := 4) (men := include_str "../../lists/wins/cd-agh-men.txt") (text := include_str "../../lists/wins/cd-agh.txt") (by native_decide)

end AnyFiles
