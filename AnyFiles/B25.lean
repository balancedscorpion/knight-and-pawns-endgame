import Solver.Place
import AnyFiles.B24

open Solve

namespace AnyFiles

def ce7 : Batch := ⟨plan 4 7 3 center, "ce",
  "afh"⟩

theorem ce7_ok : ce7.ok 2 = true := by native_decide

end AnyFiles
