import Solver.Place
import AnyFiles.A07

open Solve

namespace AnyFiles

def de2 : Batch := ⟨plan 3 2 1 center, "de",
  "bdh beh bfh dgh"⟩

theorem de2_ok : de2.ok 2 = true := by native_decide

end AnyFiles
