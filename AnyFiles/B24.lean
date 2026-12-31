import Solver.Place
import AnyFiles.B23

open Solve

namespace AnyFiles

def cf4 : Batch := ⟨plan 4 7 2 center, "cf",
  "ach"⟩

theorem cf4_ok : cf4.ok 2 = true := by native_decide

end AnyFiles
