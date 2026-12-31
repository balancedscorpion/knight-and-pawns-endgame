import Further.Verdict
import AnyFiles.Draws.AcAbh  -- one draw after the other: each of them takes much memory

open Solve

namespace AnyFiles

/-- With the knight on g1: a2 and c2 against b7, c7 and h7. -/
def draw_ac_bch : List Claim := [(filesOf "ac", filesOf "bch", 0)]

/-- Black holds: White can't force checkmate. -/
theorem draw_ac_bch_black : Shelf.holds (include_str "../../lists/draws/ac-bch-black.txt") (draw_ac_bch.map fun (c : Claim) => (c.scene, .white)) = true := by native_decide
/-- White holds, too. (For this run the colors are swapped.) -/
theorem draw_ac_bch_white : Shelf.holds (include_str "../../lists/draws/ac-bch-white.txt") (draw_ac_bch.map fun (c : Claim) => (c.swapped, .black)) = true := by native_decide

theorem draw_ac_bch_drawn : ∀ c ∈ draw_ac_bch, Drawn c.pos := drawn_of_runs draw_ac_bch_black draw_ac_bch_white (by native_decide)

end AnyFiles
