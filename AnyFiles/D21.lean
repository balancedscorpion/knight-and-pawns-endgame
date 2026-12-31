import Solver.Place
import AnyFiles.D20

open Solve

namespace AnyFiles

def bd8 : Batch := ⟨plan 4 7 3 center, "bd",
  "agh"⟩

theorem bd8_ok : bd8.ok 2 = true := by native_decide

end AnyFiles
