import Solver.Place
import AnyFiles.A24

open Solve

namespace AnyFiles

/-- c4 d4 e4 f4 c5 d5 e5 f5 -/
private def posts : List Square := [⟨26, by decide⟩, ⟨27, by decide⟩, ⟨28, by decide⟩, ⟨29, by decide⟩, ⟨34, by decide⟩, ⟨35, by decide⟩, ⟨36, by decide⟩, ⟨37, by decide⟩]

def cd9 : Batch := ⟨plan 4 7 2 posts, "cd",
  "ach"⟩

theorem cd9_ok : cd9.ok 2 = true := by native_decide

end AnyFiles
