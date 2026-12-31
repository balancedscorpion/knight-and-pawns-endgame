import Solver.Place
import AnyFiles.D01

open Solve

namespace AnyFiles

def be1 : Batch := ⟨plan 3 2 1 center, "be",
  "aeh afh bgh dgh"⟩

theorem be1_ok : be1.ok 2 = true := by native_decide

end AnyFiles
