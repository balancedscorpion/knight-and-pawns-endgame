import Solver.Place
import AnyFiles.B05

open Solve

namespace AnyFiles

def ae2 : Batch := ⟨plan 1 2 0 center, "ae",
  "abc abd abe abf acd ace acf acg ade adf adg aef aeg bcd bce bcf bcg bde bdf bdg bdh bef beg bfg bfh cde cdf cdg cef ceg cfh def deg deh dfg dfh efh - a b c d e f g h ab ac ad ae af ag ah bc bd be bf bg bh cd ce cf cg ch de df dg dh ef eg eh fg fh gh"⟩

theorem ae2_ok : ae2.ok 2 = true := by native_decide

end AnyFiles
