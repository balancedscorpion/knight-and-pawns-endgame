import Solver.Place
import AnyFiles.B22

open Solve

namespace AnyFiles

def cd8 : Batch := ⟨plan 4 7 2 center, "cd",
  "abg adh"⟩

theorem cd8_ok : cd8.ok 2 = true := by native_decide

end AnyFiles
