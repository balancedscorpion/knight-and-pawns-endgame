import Solver.Place
import AnyFiles.D12

open Solve

namespace AnyFiles

def bd5 : Batch := ⟨plan 2 4 1 center, "bd",
  "abc aeh afg ceh cfg dgh egh"⟩

theorem bd5_ok : bd5.ok 2 = true := by native_decide

end AnyFiles
