import Solver.Place
import AnyFiles.D08

open Solve

namespace AnyFiles

def bd3 : Batch := ⟨plan 1 2 0 center, "bd",
  "abc:0010 abd abe abf acd ace acf acg ade adf adg aef aeg bcd bce bcf bcg bde bdf bdg bef beg cde cdf cdg cef ceg deg - a b c d e f g h ab ac ad ae af ag ah bc bd be bf bg bh cd ce cf cg ch de df dg dh ef eg eh fg fh gh"⟩

theorem bd3_ok : bd3.ok 2 = true := by native_decide

end AnyFiles
