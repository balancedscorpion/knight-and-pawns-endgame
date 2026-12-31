import Solver.Place
import AnyFiles.D19

open Solve

namespace AnyFiles

def ce5 : Batch := ⟨plan 4 7 2 center, "ce",
  "abg ach adg"⟩

theorem ce5_ok : ce5.ok 2 = true := by native_decide

end AnyFiles
