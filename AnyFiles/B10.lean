import Solver.Place
import AnyFiles.B09

open Solve

namespace AnyFiles

def ae3 : Batch := ⟨plan 2 2 1 center, "ae",
  "abg afg afh beh bgh ceh cfg egh"⟩

theorem ae3_ok : ae3.ok 2 = true := by native_decide

end AnyFiles
