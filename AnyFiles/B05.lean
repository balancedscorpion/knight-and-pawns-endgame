import Solver.Place
import AnyFiles.B04

open Solve

namespace AnyFiles

def bc2 : Batch := ⟨plan 3 2 1 center, "bc",
  "cgh dgh efh egh"⟩

theorem bc2_ok : bc2.ok 2 = true := by native_decide

end AnyFiles
