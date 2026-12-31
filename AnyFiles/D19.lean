import Solver.Place
import AnyFiles.D18

open Solve

namespace AnyFiles

def ae6 : Batch := ⟨plan 4 7 2 center, "ae",
  "ach agh"⟩

theorem ae6_ok : ae6.ok 2 = true := by native_decide

end AnyFiles
