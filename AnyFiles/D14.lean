import Solver.Place
import AnyFiles.D13

open Solve

namespace AnyFiles

def ab6 : Batch := ⟨plan 2 4 1 center, "ab",
  "ade adg def deh efh"⟩

theorem ab6_ok : ab6.ok 2 = true := by native_decide

end AnyFiles
