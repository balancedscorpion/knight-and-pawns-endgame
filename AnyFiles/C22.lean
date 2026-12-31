import Solver.Place
import AnyFiles.C21

open Solve

namespace AnyFiles

def ac8 : Batch := ⟨plan 4 7 3 center, "ac",
  "agh beh fgh"⟩

theorem ac8_ok : ac8.ok 2 = true := by native_decide

end AnyFiles
