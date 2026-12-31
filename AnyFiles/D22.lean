import Solver.Place
import AnyFiles.D21

open Solve

namespace AnyFiles

def ad7 : Batch := ⟨plan 4 7 3 center, "ad",
  "agh"⟩

theorem ad7_ok : ad7.ok 2 = true := by native_decide

end AnyFiles
