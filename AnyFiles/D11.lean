import Solver.Place
import AnyFiles.D10

open Solve

namespace AnyFiles

def ab4 : Batch := ⟨plan 2 2 1 center, "ab",
  "cdg cef ceh cfg cfh dfg dfh"⟩

theorem ab4_ok : ab4.ok 2 = true := by native_decide

end AnyFiles
