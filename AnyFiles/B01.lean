import Solver.Place

open Solve

namespace AnyFiles

def ad1 : Batch := ⟨plan 3 2 1 center, "ad",
  "abg afg cdh dgh egh"⟩

theorem ad1_ok : ad1.ok 2 = true := by native_decide

end AnyFiles
