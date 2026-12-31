import Solver.Place
import AnyFiles.C17

open Solve

namespace AnyFiles

def ac6 : Batch := ⟨plan 4 7 2 center, "ac",
  "dgh efg efh egh"⟩

theorem ac6_ok : ac6.ok 2 = true := by native_decide

end AnyFiles
