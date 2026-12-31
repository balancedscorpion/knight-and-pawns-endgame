import Solver.Place
import AnyFiles.C14

open Solve

namespace AnyFiles

def af3 : Batch := ⟨plan 2 4 1 center, "af",
  "bch fgh"⟩

theorem af3_ok : af3.ok 2 = true := by native_decide

end AnyFiles
