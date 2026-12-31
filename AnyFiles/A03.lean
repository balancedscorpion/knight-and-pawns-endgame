import Solver.Place
import AnyFiles.A02

open Solve

namespace AnyFiles

def cd1 : Batch := ⟨plan 3 2 1 center, "cd",
  "abc acg adg aeg"⟩

theorem cd1_ok : cd1.ok 2 = true := by native_decide

end AnyFiles
