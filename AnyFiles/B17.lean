import Solver.Place
import AnyFiles.B16

open Solve

namespace AnyFiles

def ae4 : Batch := ⟨plan 2 4 1 center, "ae",
  "efg"⟩

theorem ae4_ok : ae4.ok 2 = true := by native_decide

end AnyFiles
