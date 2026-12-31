import Solver.Place
import AnyFiles.A17

open Solve

namespace AnyFiles

def bd6 : Batch := ⟨plan 4 7 2 center, "bd",
  "bch bgh efg fgh"⟩

theorem bd6_ok : bd6.ok 2 = true := by native_decide

end AnyFiles
