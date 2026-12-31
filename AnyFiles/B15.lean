import Solver.Place
import AnyFiles.B14

open Solve

namespace AnyFiles

def ad4 : Batch := ⟨plan 2 4 1 center, "ad",
  "adh ah bfg cdg cgh"⟩

theorem ad4_ok : ad4.ok 2 = true := by native_decide

end AnyFiles
