import Solver.Place
import AnyFiles.C04

open Solve

namespace AnyFiles

def bf2 : Batch := ⟨plan 2 2 1 center, "bf",
  "abc aeh afh bgh cdh dgh"⟩

theorem bf2_ok : bf2.ok 2 = true := by native_decide

end AnyFiles
