import Solver.Place
import AnyFiles.A04

open Solve

namespace AnyFiles

def ae1 : Batch := ⟨plan 3 2 1 center, "ae",
  "adh aeh cdh dgh"⟩

theorem ae1_ok : ae1.ok 2 = true := by native_decide

end AnyFiles
