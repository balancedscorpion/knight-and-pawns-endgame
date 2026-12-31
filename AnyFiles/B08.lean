import Solver.Place
import AnyFiles.B07

open Solve

namespace AnyFiles

def af2 : Batch := ⟨plan 2 2 1 center, "af",
  "adh aeh bcd cde cgh dgh"⟩

theorem af2_ok : af2.ok 2 = true := by native_decide

end AnyFiles
