import Solver.Place
import AnyFiles.A09

open Solve

namespace AnyFiles

def bc4 : Batch := ⟨plan 3 2 1 center, "bc",
  "ach agh bgh"⟩

theorem bc4_ok : bc4.ok 2 = true := by native_decide

end AnyFiles
