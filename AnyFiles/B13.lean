import Solver.Place
import AnyFiles.B12

open Solve

namespace AnyFiles

def bd4 : Batch := ⟨plan 2 2 1 center, "bd",
  "bfg deh dfg dfh"⟩

theorem bd4_ok : bd4.ok 2 = true := by native_decide

end AnyFiles
