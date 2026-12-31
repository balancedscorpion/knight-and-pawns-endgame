import Solver.Place
import AnyFiles.C18

open Solve

namespace AnyFiles

def af4 : Batch := ⟨plan 4 7 2 center, "af",
  "abh ach agh cdh"⟩

theorem af4_ok : af4.ok 2 = true := by native_decide

end AnyFiles
