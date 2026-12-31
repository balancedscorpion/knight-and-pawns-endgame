import Solver.Place
import AnyFiles.C13

open Solve

namespace AnyFiles

def cd5 : Batch := ⟨plan 2 4 1 center, "cd",
  "bdh efg efh"⟩

theorem cd5_ok : cd5.ok 2 = true := by native_decide

end AnyFiles
