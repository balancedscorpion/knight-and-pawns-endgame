import Solver.Place
import AnyFiles.B20

open Solve

namespace AnyFiles

def ad6 : Batch := ⟨plan 4 7 2 center, "ad",
  "ach aeh afh"⟩

theorem ad6_ok : ad6.ok 2 = true := by native_decide

end AnyFiles
