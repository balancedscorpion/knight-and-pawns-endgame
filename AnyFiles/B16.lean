import Solver.Place
import AnyFiles.B15

open Solve

namespace AnyFiles

def bc5 : Batch := ⟨plan 2 4 1 center, "bc",
  "beh cfh"⟩

theorem bc5_ok : bc5.ok 2 = true := by native_decide

end AnyFiles
