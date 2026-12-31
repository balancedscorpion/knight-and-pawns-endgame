import Solver.Place
import AnyFiles.A05

open Solve

namespace AnyFiles

def be3 : Batch := ⟨plan 2 2 1 center, "be",
  "abg afg beh cdh cgh egh"⟩

theorem be3_ok : be3.ok 2 = true := by native_decide

end AnyFiles
