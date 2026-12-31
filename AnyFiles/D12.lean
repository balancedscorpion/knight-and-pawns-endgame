import Solver.Place
import AnyFiles.D11

open Solve

namespace AnyFiles

def de4 : Batch := ⟨plan 2 2 1 center, "de",
  "bcg bdg beg bfg"⟩

theorem de4_ok : de4.ok 2 = true := by native_decide

end AnyFiles
