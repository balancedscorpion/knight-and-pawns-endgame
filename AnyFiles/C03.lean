import Solver.Place
import AnyFiles.C02

open Solve

namespace AnyFiles

def ab1 : Batch := ⟨plan 3 2 1 center, "ab",
  "abg adh aeh afh bdh"⟩

theorem ab1_ok : ab1.ok 2 = true := by native_decide

end AnyFiles
