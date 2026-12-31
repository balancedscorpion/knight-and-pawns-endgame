import Proof.General

/-!
# The general theorem
-/

/-- One move for every position that can come up. Found by the programs in `search/`, checked here. -/
def generalList : String := include_str "../lists/general.txt"

/-- Lean goes through the list: every line passes, and every legal case is in it. -/
theorem general_accepted : accepted 50 generalList = true := by native_decide

/-- So many legal positions the general theorem is about. -/
theorem number_of_cases : starts.size = 2233676 := by native_decide

/-- **The general theorem.**
White: king `K` and knight `N` anywhere on the first four ranks, pawns on d2 and e2.
Black: king `k` anywhere on the last four ranks, at most three pawns, anywhere on c6, d6, e6, f6, c7, d7, e7, f7.
If the position is legal and White is to move, White forces checkmate within 99 half-moves, that is by his 50th move.
(`rank` counts from 0, so `K.rank < 4` are the first four ranks.) -/
theorem white_wins {K k N : Square} {P : List Square} (hK : K.rank < 4) (hk : 4 ≤ k.rank) (hN : N.rank < 4)
    (hP : P.Sublist block) (three : P.length ≤ 3) (legal : Legal K k N P) : Forces .white 99 (setup K k N P) :=
  forces_of_accepted general_accepted hK hk hN hP three legal
