import Solver.Place
import AnyFiles.A23

open Solve

namespace AnyFiles

def cf5 : Batch := ⟨plan 4 7 3 center, "cf",
  "abh:0110 adh"⟩

theorem cf5_ok : cf5.ok 2 = true := by native_decide

end AnyFiles
