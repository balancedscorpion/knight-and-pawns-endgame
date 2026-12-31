import Solver.Place
import AnyFiles.D05

open Solve

namespace AnyFiles

def bd2 : Batch := ⟨plan 3 2 1 center, "bd",
  "abg adh bdh beh"⟩

theorem bd2_ok : bd2.ok 2 = true := by native_decide

end AnyFiles
