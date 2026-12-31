import Solver.Place
import AnyFiles.B13

open Solve

namespace AnyFiles

def be4 : Batch := ⟨plan 2 4 1 center, "be",
  "adh bch bdh efg"⟩

theorem be4_ok : be4.ok 2 = true := by native_decide

end AnyFiles
