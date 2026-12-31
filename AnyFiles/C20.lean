import Solver.Place
import AnyFiles.C19

open Solve

namespace AnyFiles

def de6 : Batch := ⟨plan 4 7 2 center, "de",
  "abc ach afg"⟩

theorem de6_ok : de6.ok 2 = true := by native_decide

end AnyFiles
