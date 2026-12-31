import Solver.Place
import AnyFiles.A03

open Solve

namespace AnyFiles

def bc1 : Batch := ⟨plan 2 2 1 center, "bc",
  "adh afh bch cdh ceh cfg def deh dfg"⟩

theorem bc1_ok : bc1.ok 2 = true := by native_decide

end AnyFiles
