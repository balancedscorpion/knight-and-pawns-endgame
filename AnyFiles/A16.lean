import Solver.Place
import AnyFiles.A15

open Solve

namespace AnyFiles

def ag3 : Batch := ⟨plan 2 4 1 center, "ag",
  "cde"⟩

theorem ag3_ok : ag3.ok 2 = true := by native_decide

end AnyFiles
