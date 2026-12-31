import Solver.Place
import AnyFiles.B21

open Solve

namespace AnyFiles

def ce6 : Batch := ⟨plan 4 7 2 center, "ce",
  "aeh afg fgh"⟩

theorem ce6_ok : ce6.ok 2 = true := by native_decide

end AnyFiles
