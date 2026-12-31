import Solver.Place
import AnyFiles.C06

open Solve

namespace AnyFiles

def cd3 : Batch := ⟨plan 3 2 1 center, "cd",
  "bch bgh cgh dgh"⟩

theorem cd3_ok : cd3.ok 2 = true := by native_decide

end AnyFiles
