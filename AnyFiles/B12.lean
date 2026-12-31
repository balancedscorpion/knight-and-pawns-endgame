import Solver.Place
import AnyFiles.B11

open Solve

namespace AnyFiles

def bf3 : Batch := ⟨plan 3 2 1 center, "bf",
  "adh"⟩

theorem bf3_ok : bf3.ok 2 = true := by native_decide

end AnyFiles
