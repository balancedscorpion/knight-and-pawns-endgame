import Results.General

/-!
# Level 9 is one case of the general theorem
-/

def level9 : Position := .ofRows .white
  [ "....k...",
    "..ppp...",
    "........",
    "........",
    "........",
    "........",
    "...PP...",
    "....K.N." ]

/-- White's king is on e1 (4), Black's on e8 (60), the knight on g1 (6), Black's pawns are on c7, d7 and e7 (50, 51, 52). -/
theorem level9_is_a_case : level9 = setup 4 60 6 [50, 51, 52] := by decide

/-- White wins Level 9 by his 50th move, whatever Black does. -/
theorem level9_won : Forces .white 99 level9 := by
  rw [level9_is_a_case]
  exact white_wins (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- So it is neither drawn nor lost. -/
theorem level9_not_drawn_not_lost : ¬ Drawn level9 ∧ ¬ Wins .black level9 :=
  ⟨fun d => d.1 ⟨99, level9_won⟩, fun ⟨m, b⟩ => not_both 99 m level9 level9_won b⟩
