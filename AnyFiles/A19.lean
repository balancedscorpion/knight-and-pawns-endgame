import Solver.Place
import AnyFiles.A18

open Solve

namespace AnyFiles

def bf5 : Batch := ⟨plan 4 7 2 center, "bf",
  "abh ach"⟩

theorem bf5_ok : bf5.ok 2 = true := by native_decide

end AnyFiles
