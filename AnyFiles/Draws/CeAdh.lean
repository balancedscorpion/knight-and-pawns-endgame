import Further.Verdict

open Solve

namespace AnyFiles

/-- With the knight on b1: c2 and e2 against a7, d7 and h7. The second one is the mirror image of d2 and f2 against a7, e7 and h7 with the knight on g1. -/
def draw_ce_adh : List Claim := [(filesOf "ce", filesOf "adh", 1), (filesOf "ce", filesOf "adh", 2)]

/-- Black holds: White can't force checkmate. -/
theorem draw_ce_adh_black : Shelf.holds (include_str "../../lists/draws/ce-adh-black.txt") (draw_ce_adh.map fun (c : Claim) => (c.scene, .white)) = true := by native_decide
/-- White holds, too. (For this run the colors are swapped.) -/
theorem draw_ce_adh_white : Shelf.holds (include_str "../../lists/draws/ce-adh-white.txt") (draw_ce_adh.map fun (c : Claim) => (c.swapped, .black)) = true := by native_decide

theorem draw_ce_adh_drawn : ∀ c ∈ draw_ce_adh, Drawn c.pos := drawn_of_runs draw_ce_adh_black draw_ce_adh_white (by native_decide)

end AnyFiles
