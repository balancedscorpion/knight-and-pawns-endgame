import Solver.Place
import AnyFiles.B02

open Solve

namespace AnyFiles

def ad2 : Batch := ⟨plan 2 2 1 center, "ad",
  "adg bcg bdh bfh ceh cfg cfh def deh dfg efh"⟩

theorem ad2_ok : ad2.ok 2 = true := by native_decide

end AnyFiles
