import Solver.Place
import AnyFiles.B19

open Solve

namespace AnyFiles

def ac7 : Batch := ⟨plan 4 7 2 center, "ac",
  "adh aeh afg afh"⟩

theorem ac7_ok : ac7.ok 2 = true := by native_decide

end AnyFiles
