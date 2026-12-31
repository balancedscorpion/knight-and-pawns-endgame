import Solver.Place
import AnyFiles.A19

open Solve

namespace AnyFiles

def bc6 : Batch := ⟨plan 4 7 2 center, "bc",
  "efg fgh"⟩

theorem bc6_ok : bc6.ok 2 = true := by native_decide

end AnyFiles
