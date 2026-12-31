import Solver.Place
import AnyFiles.C11

open Solve

namespace AnyFiles

def ah2 : Batch := ⟨plan 2 2 1 center, "ah",
  "bcd efg"⟩

theorem ah2_ok : ah2.ok 2 = true := by native_decide

end AnyFiles
