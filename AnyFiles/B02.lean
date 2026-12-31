import Solver.Place
import AnyFiles.B01

open Solve

namespace AnyFiles

def bf1 : Batch := ⟨plan 1 2 0 center, "bf",
  "abd abe abf abg acd ace acf acg ade adf adg aef aeg afg bcd bce bcf bcg bde bdf bdg bdh bef beg beh bfg bfh cde cdf cdg cef ceg ceh cfg cfh cgh def deg deh dfg dfh efg efh egh - a b c d e f g h ab ac ad ae af ag ah bc bd be bf bg bh cd ce cf cg ch de df dg dh ef eg eh fg fh gh"⟩

theorem bf1_ok : bf1.ok 2 = true := by native_decide

end AnyFiles
