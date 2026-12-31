import Solver.Place
import AnyFiles.C09

open Solve

namespace AnyFiles

def ce3 : Batch := ⟨plan 2 2 1 center, "ce",
  "abe bdh cdh efh"⟩

theorem ce3_ok : ce3.ok 2 = true := by native_decide

end AnyFiles
