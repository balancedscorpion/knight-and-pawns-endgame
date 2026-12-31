import Solver.Place

open Solve

namespace AnyFiles

def bd1 : Batch := ⟨plan 3 2 1 center, "bd",
  "bfh cdh cfh def efh"⟩

theorem bd1_ok : bd1.ok 2 = true := by native_decide

end AnyFiles
