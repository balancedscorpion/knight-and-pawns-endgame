import Solver.Place
import AnyFiles.D15

open Solve

namespace AnyFiles

def ad5 : Batch := ⟨plan 4 7 2 center, "ad",
  "beh bgh efg fgh"⟩

theorem ad5_ok : ad5.ok 2 = true := by native_decide

end AnyFiles
