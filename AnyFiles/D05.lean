import Solver.Place
import AnyFiles.D04

open Solve

namespace AnyFiles

def bc3 : Batch := ⟨plan 1 2 0 center, "bc",
  "abc abd abe abf abg acd ace acf acg ade adf adg aef aeg aeh afg bcd bce bcf bcg bde bdf bdg bdh bef beg bfg bfh cde cdf cdg cef ceg cfh:1001 deg dfh - a b c d e f g h ab ac ad ae af ag ah bc bd be bf bg bh cd ce cf cg ch de df dg dh ef eg eh fg fh gh"⟩

theorem bc3_ok : bc3.ok 2 = true := by native_decide

end AnyFiles
