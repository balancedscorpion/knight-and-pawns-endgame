import Solver.Place
import AnyFiles.A12

open Solve

namespace AnyFiles

def ac4 : Batch := ⟨plan 2 4 1 center, "ac",
  "abg ach ah bef bfg bh cfh def dfg gh"⟩

theorem ac4_ok : ac4.ok 2 = true := by native_decide

end AnyFiles
