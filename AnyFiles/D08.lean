import Solver.Place
import AnyFiles.D07

open Solve

namespace AnyFiles

def cd4 : Batch := ⟨plan 1 2 0 center, "cd",
  "abd abe acd ace acf ade bcd bce bcf bcg bde bdf bdg bdh:1110 bef beg bfg bfh cde cdf cdg cdh cef ceg ceh cfh def deg deh dfh efh:1101 - a b c d e f g h ab ac ad ae af ag bc bd be bf bg bh cd ce cf cg ch de df dg dh ef eg eh fg fh gh"⟩

theorem cd4_ok : cd4.ok 2 = true := by native_decide

end AnyFiles
