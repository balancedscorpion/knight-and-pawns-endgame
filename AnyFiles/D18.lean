import Solver.Place
import AnyFiles.D17

open Solve

namespace AnyFiles

def ab8 : Batch := ⟨plan 4 7 2 center, "ab",
  "abh ach agh bch"⟩

theorem ab8_ok : ab8.ok 2 = true := by native_decide

end AnyFiles
