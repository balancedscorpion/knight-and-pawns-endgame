import Solver.Place

open Solve

namespace AnyFiles

def ac1 : Batch := ⟨plan 3 2 1 center, "ac",
  "adg aeg bdg ceh cfg dfh"⟩

theorem ac1_ok : ac1.ok 2 = true := by native_decide

end AnyFiles
