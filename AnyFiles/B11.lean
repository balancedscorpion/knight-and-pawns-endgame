import Solver.Place
import AnyFiles.B10

open Solve

namespace AnyFiles

def cf2 : Batch := ⟨plan 2 2 1 center, "cf",
  "abg afg bch bgh"⟩

theorem cf2_ok : cf2.ok 2 = true := by native_decide

end AnyFiles
