import Solver.Place
import AnyFiles.A21

open Solve

namespace AnyFiles

def ae7 : Batch := ⟨plan 4 7 3 center, "ae",
  "abh"⟩

theorem ae7_ok : ae7.ok 2 = true := by native_decide

end AnyFiles
