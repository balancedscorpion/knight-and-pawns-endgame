import Solver.Place
import AnyFiles.A11

open Solve

namespace AnyFiles

def ac3 : Batch := ⟨plan 1 2 0 center, "ac",
  "abd abe abf acd ace acf ade adf bcd bce bcf bde bdf cdf ceg - a b c d e f g h ab ac ad ae af ag bc bd be bf bg cd ce cf cg ch de df dg dh ef eg eh fg fh"⟩

theorem ac3_ok : ac3.ok 2 = true := by native_decide

end AnyFiles
