import Solver.Place
import AnyFiles.C20

open Solve

namespace AnyFiles

def cd7 : Batch := ⟨plan 4 7 2 center, "cd",
  "aeh ah fgh"⟩

theorem cd7_ok : cd7.ok 2 = true := by native_decide

end AnyFiles
