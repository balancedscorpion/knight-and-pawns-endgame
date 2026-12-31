import Solver.Place
import AnyFiles.A22

open Solve

namespace AnyFiles

def be6 : Batch := ⟨plan 4 7 3 center, "be",
  "abh"⟩

theorem be6_ok : be6.ok 2 = true := by native_decide

end AnyFiles
