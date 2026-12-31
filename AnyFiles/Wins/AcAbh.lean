import Further.Listed

open Solve

namespace AnyFiles

/-- The solver alone finds no win here. With a list it does. -/
def list_ac_abh : Batch := ⟨plan 4 7 3 center, "ac", "abh:0110"⟩

theorem list_ac_abh_won : ∀ c ∈ list_ac_abh.claims, c.Won :=
  Batch.won_of_list (tasks := 4) (men := include_str "../../lists/wins/ac-abh-men.txt") (text := include_str "../../lists/wins/ac-abh.txt") (by native_decide)

end AnyFiles
