import Solver.Place
import AnyFiles.A10

open Solve

namespace AnyFiles

def ab5 : Batch := ⟨plan 1 2 0 center, "ab",
  "abc abd abe abf acd ace acf acg adf adg:1101 aef aeg bcd bce bcf bde bdf bdg beg cdf ceg - a b c d e f g h ab ac ad ae af ag ah bc bd be bf bg bh cd ce cf cg ch de df dg dh ef eg eh fg fh gh"⟩

theorem ab5_ok : ab5.ok 2 = true := by native_decide

end AnyFiles
