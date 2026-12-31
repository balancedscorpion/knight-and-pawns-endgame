import Solver.Place
import AnyFiles.A13

open Solve

namespace AnyFiles

def bf4 : Batch := ⟨plan 2 4 1 center, "bf",
  "agh bch fgh"⟩

theorem bf4_ok : bf4.ok 2 = true := by native_decide

end AnyFiles
