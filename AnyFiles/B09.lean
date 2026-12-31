import Solver.Place
import AnyFiles.B08

open Solve

namespace AnyFiles

def ce2 : Batch := ⟨plan 3 2 1 center, "ce",
  "aeg beh cgh egh"⟩

theorem ce2_ok : ce2.ok 2 = true := by native_decide

end AnyFiles
