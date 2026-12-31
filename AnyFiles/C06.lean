import Solver.Place
import AnyFiles.C05

open Solve

namespace AnyFiles

def bg2 : Batch := ⟨plan 2 2 1 center, "bg",
  "abc cde def fgh"⟩

theorem bg2_ok : bg2.ok 2 = true := by native_decide

end AnyFiles
