import Solver.Place
import AnyFiles.A16

open Solve

namespace AnyFiles

def ac5 : Batch := ⟨plan 4 7 2 center, "ac",
  "bfh cdh cgh deh"⟩

theorem ac5_ok : ac5.ok 2 = true := by native_decide

end AnyFiles
