import Solver.Place
import AnyFiles.D16

open Solve

namespace AnyFiles

def bd7 : Batch := ⟨plan 4 7 2 center, "bd",
  "abh ach afh"⟩

theorem bd7_ok : bd7.ok 2 = true := by native_decide

end AnyFiles
