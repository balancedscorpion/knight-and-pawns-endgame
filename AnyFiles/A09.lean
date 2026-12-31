import Solver.Place
import AnyFiles.A08

open Solve

namespace AnyFiles

def ad3 : Batch := ⟨plan 1 2 0 center, "ad",
  "abc abd abe abf acd ace acf acg ade adf aef aeg bcd bce bcf bde bdf bdg bef beg cde cdf cdg:1001 cef ceg deg dfh - a b c d e f g h ab ac ad ae af ag bc bd be bf bg bh cd ce cf cg ch de df dg dh ef eg eh fg fh gh"⟩

theorem ad3_ok : ad3.ok 2 = true := by native_decide

end AnyFiles
