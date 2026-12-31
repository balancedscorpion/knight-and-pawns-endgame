import Solver.Place
import AnyFiles.B17

open Solve

namespace AnyFiles

def ab7 : Batch := ⟨plan 4 7 2 center, "ab",
  "cdh dgh efg fgh"⟩

theorem ab7_ok : ab7.ok 2 = true := by native_decide

end AnyFiles
