import Further.Listed

open Solve

namespace AnyFiles

/-- The solver alone finds no win here. With a list it does. -/
def list_ac_bch : Batch := ⟨plan 4 7 3 center, "ac", "bch:0111"⟩

theorem list_ac_bch_won : ∀ c ∈ list_ac_bch.claims, c.Won :=
  Batch.won_of_list (tasks := 4) (men := include_str "../../lists/wins/ac-bch-men.txt") (text := include_str "../../lists/wins/ac-bch.txt") (by native_decide)

end AnyFiles
