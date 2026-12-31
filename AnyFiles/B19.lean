import Solver.Place
import AnyFiles.B18

open Solve

namespace AnyFiles

def ae5 : Batch := ⟨plan 4 7 2 center, "ae",
  "bch cgh fgh"⟩

theorem ae5_ok : ae5.ok 2 = true := by native_decide

end AnyFiles
