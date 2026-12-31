import Solver.Place
import AnyFiles.A14

open Solve

namespace AnyFiles

def de5 : Batch := ⟨plan 2 4 1 center, "de",
  "ah bcd"⟩

theorem de5_ok : de5.ok 2 = true := by native_decide

end AnyFiles
