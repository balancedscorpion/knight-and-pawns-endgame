import Solver.Place
import AnyFiles.D09

open Solve

namespace AnyFiles

def ab3 : Batch := ⟨plan 2 2 1 center, "ab",
  "afg bcg bef bfg bfh cde"⟩

theorem ab3_ok : ab3.ok 2 = true := by native_decide

end AnyFiles
