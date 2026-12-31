import Solver.Place
import AnyFiles.C08

open Solve

namespace AnyFiles

def de3 : Batch := ⟨plan 1 2 0 center, "de",
  "abd abf acd ace acf ade adf aef bce bcf bde bdf bef cde cdf cdg cdh cef ceg ceh cfg cfh cgh def deg deh dfg dfh efh egh - a b c d e f g h ab ac ad ae af ag bc bd be bf bg bh cd ce cf cg ch de df dg dh ef eg eh fg fh gh"⟩

theorem de3_ok : de3.ok 2 = true := by native_decide

end AnyFiles
