import Solver.Place
import AnyFiles.C15

open Solve

namespace AnyFiles

def ah3 : Batch := ⟨plan 2 4 1 center, "ah",
  "cde"⟩

theorem ah3_ok : ah3.ok 2 = true := by native_decide

end AnyFiles
