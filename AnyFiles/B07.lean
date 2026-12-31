import Solver.Place
import AnyFiles.B06

open Solve

namespace AnyFiles

def cd2 : Batch := ⟨plan 2 2 1 center, "cd",
  "abf adf aef beh cfg dfg egh"⟩

theorem cd2_ok : cd2.ok 2 = true := by native_decide

end AnyFiles
