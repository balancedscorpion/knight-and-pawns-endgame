import Further.Verdict
import AnyFiles.Draws.CeAdh  -- one draw after the other: each of them takes much memory

open Solve

namespace AnyFiles

/-- With the knight on g1: a2 and c2 against a7, b7 and h7. The second one is the mirror image of f2 and h2 against a7, g7 and h7 with the knight on b1. -/
def draw_ac_abh : List Claim := [(filesOf "ac", filesOf "abh", 0), (filesOf "ac", filesOf "abh", 3)]

/-- Black holds: White can't force checkmate. -/
theorem draw_ac_abh_black : Shelf.holds (include_str "../../lists/draws/ac-abh-black.txt") (draw_ac_abh.map fun (c : Claim) => (c.scene, .white)) = true := by native_decide
/-- White holds, too. (For this run the colors are swapped.) -/
theorem draw_ac_abh_white : Shelf.holds (include_str "../../lists/draws/ac-abh-white.txt") (draw_ac_abh.map fun (c : Claim) => (c.swapped, .black)) = true := by native_decide

theorem draw_ac_abh_drawn : ∀ c ∈ draw_ac_abh, Drawn c.pos := drawn_of_runs draw_ac_abh_black draw_ac_abh_white (by native_decide)

end AnyFiles
