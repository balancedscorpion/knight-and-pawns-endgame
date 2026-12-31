import Solver.Place
import AnyFiles.C16

open Solve

namespace AnyFiles

def be5 : Batch := ⟨plan 4 7 2 center, "be",
  "ach agh fgh"⟩

theorem be5_ok : be5.ok 2 = true := by native_decide

end AnyFiles
