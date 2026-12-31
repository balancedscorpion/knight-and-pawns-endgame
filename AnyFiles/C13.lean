import Solver.Place
import AnyFiles.C12

open Solve

namespace AnyFiles

def ce4 : Batch := ⟨plan 2 4 1 center, "ce",
  "abc acg ah bch bgh ceh dgh efg gh"⟩

theorem ce4_ok : ce4.ok 2 = true := by native_decide

end AnyFiles
