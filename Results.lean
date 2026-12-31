import Results.General
import Results.Level9
import Results.Examples

/-! What each result rests on: Lean's usual axioms (`propext`, `Classical.choice`, `Quot.sound`), and for every list
one more, with `native_decide` in its name: that Lean's compiler evaluated the check correctly. -/

-- the theorems of the method
#print axioms WinList.forces
#print axioms HoldList.never_loses
#print axioms win_iff
#print axioms hold_iff
#print axioms exactly_one
#print axioms Book.wins
#print axioms Book.holds
#print axioms Forces.mirror

-- the results
#print axioms white_wins
#print axioms level9_won
#print axioms drawn_example
#print axioms lost_example
#print axioms other_pawns_white_wins
#print axioms opera_game_mate_in_two
