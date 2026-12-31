import Solver.Place
import AnyFiles.C03

open Solve

namespace AnyFiles

def be2 : Batch := ⟨plan 1 2 0 center, "be",
  "abc abd abe abf acd ace acf acg ade adf adg aef aeg bcd bce bcf bcg bde bdf bdg bdh:1110 bef beg bfg bfh cde cdf cdg cef ceg ceh cfg cfh def deg deh dfg dfh efh - a b c d e f g h ab ac ad ae af ag ah bc bd be bf bg bh cd ce cf cg ch de df dg dh ef eg eh fg fh gh"⟩

theorem be2_ok : be2.ok 2 = true := by native_decide

end AnyFiles
