import Solver.Place
import AnyFiles.D03

open Solve

namespace AnyFiles

def ab2 : Batch := ⟨plan 3 2 1 center, "ab",
  "beh bgh cgh deg egh"⟩

theorem ab2_ok : ab2.ok 2 = true := by native_decide

end AnyFiles
