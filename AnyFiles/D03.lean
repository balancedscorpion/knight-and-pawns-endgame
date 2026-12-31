import Solver.Place
import AnyFiles.D02

open Solve

namespace AnyFiles

def cf1 : Batch := ⟨plan 1 2 0 center, "cf",
  "abd abe abf acd ace acf acg ade adf adg aef aeg bcd bce bcf bcg bde bdf bdg bdh bef beg beh bfg bfh cde cdf cdg cdh cef ceg ceh cfg cfh cgh def deg deh dfg dfh dgh efg efh egh - a b c d e f g h ab ac ad ae af ag bc bd be bf bg bh cd ce cf cg ch de df dg dh ef eg eh fg fh gh"⟩

theorem cf1_ok : cf1.ok 2 = true := by native_decide

end AnyFiles
