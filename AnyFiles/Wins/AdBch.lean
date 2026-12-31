import Further.Listed

open Solve

namespace AnyFiles

/-- The solver alone finds no win here. With a list it does. -/
def list_ad_bch : Batch := ⟨plan 4 7 3 center, "ad", "bch:0100"⟩

theorem list_ad_bch_won : ∀ c ∈ list_ad_bch.claims, c.Won :=
  Batch.won_of_list (tasks := 4) (men := include_str "../../lists/wins/ad-bch-men.txt") (text := include_str "../../lists/wins/ad-bch.txt") (by native_decide)

end AnyFiles
