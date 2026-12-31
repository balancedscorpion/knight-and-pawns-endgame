import Further.Listed

open Solve

namespace AnyFiles

/-- The solver alone finds no win here. With a list it does. -/
def list_de_abh : Batch := ⟨plan 4 7 3 center, "de", "abh:1111"⟩

theorem list_de_abh_won : ∀ c ∈ list_de_abh.claims, c.Won :=
  Batch.won_of_list (tasks := 4) (men := include_str "../../lists/wins/de-abh-men.txt") (text := include_str "../../lists/wins/de-abh.txt") (by native_decide)

end AnyFiles
