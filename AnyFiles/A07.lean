import Solver.Place
import AnyFiles.A06

open Solve

namespace AnyFiles

def ce1 : Batch := ⟨plan 1 2 0 center, "ce",
  "abd abf acd ace acf ade adf aef bcd bce bcf bcg bde bdf bdg bef beg bfg bfh cde cdf cdg cef ceg ceh:1110 cfg cfh def deg deh dfg dfh - a b c d e f g h ab ac ad ae af ag bc bd be bf bg bh cd ce cf cg ch de df dg dh ef eg eh fg fh"⟩

theorem ce1_ok : ce1.ok 2 = true := by native_decide

end AnyFiles
