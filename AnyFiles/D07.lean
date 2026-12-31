import Solver.Place
import AnyFiles.D06

open Solve

namespace AnyFiles

def de1 : Batch := ⟨plan 3 2 1 center, "de",
  "abe acg adg aeg"⟩

theorem de1_ok : de1.ok 2 = true := by native_decide

end AnyFiles
