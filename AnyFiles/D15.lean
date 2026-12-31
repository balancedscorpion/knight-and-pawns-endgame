import Solver.Place
import AnyFiles.D14

open Solve

namespace AnyFiles

def cf3 : Batch := ⟨plan 2 4 1 center, "cf",
  "abc ah"⟩

theorem cf3_ok : cf3.ok 2 = true := by native_decide

end AnyFiles
