import Solver.Place
import AnyFiles.A20

open Solve

namespace AnyFiles

def cd6 : Batch := ⟨plan 4 7 3 center, "cd",
  "afh"⟩

theorem cd6_ok : cd6.ok 2 = true := by native_decide

end AnyFiles
