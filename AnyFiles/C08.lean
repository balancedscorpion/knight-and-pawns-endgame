import Solver.Place
import AnyFiles.C07

open Solve

namespace AnyFiles

def ac2 : Batch := ⟨plan 2 2 1 center, "ac",
  "abc acg aef bcg beg cde cdg cef deg"⟩

theorem ac2_ok : ac2.ok 2 = true := by native_decide

end AnyFiles
