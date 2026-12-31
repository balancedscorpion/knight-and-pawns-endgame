import Solver.Place
import AnyFiles.C10

open Solve

namespace AnyFiles

def ag2 : Batch := ⟨plan 2 2 1 center, "ag",
  "abc bcd def"⟩

theorem ag2_ok : ag2.ok 2 = true := by native_decide

end AnyFiles
