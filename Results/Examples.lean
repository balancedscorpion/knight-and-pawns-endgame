import Proof.Any

/-!
# Won, drawn, lost, other pawns, other men

Three positions with the same pawns, White's king on e1, and White to move. Only the knight and Black's king stand elsewhere.

* knight g1, king e8: White wins. That is Level 9, see `Results/Level9.lean`.
* knight a8, king d8: a draw. The knight only gets a pawn for itself.
* knight h8, king g7: Black wins. The knight is lost for nothing.
-/

def drawnExample : Position := .ofRows .white
  [ "N..k....",
    "..ppp...",
    "........",
    "........",
    "........",
    "........",
    "...PP...",
    "....K..." ]

def lostExample : Position := .ofRows .white
  [ ".......N",
    "..ppp.k.",
    "........",
    "........",
    "........",
    "........",
    "...PP...",
    "....K..." ]

/-- Neither side can force checkmate. One list shows it for White, one for Black. -/
theorem drawn_example : Drawn drawnExample :=
  drawn_of_texts (white := include_str "../lists/drawn-white.txt") (black := include_str "../lists/drawn-black.txt")
    (by native_decide) (by native_decide)

/-- Black forces checkmate within 100 half-moves, that is by his 50th move. -/
theorem lost_example : Forces .black 100 lostExample :=
  forces_of_text (n := 49) (text := include_str "../lists/lost-black.txt") (by native_decide)

/-! ## Other pawns

White has the pawns c2 and d2, Black has b7, c7 and d7. This is what `search/bin/place` printed for the position. -/

def other_pawns : Position := .ofRows .white
  [ "....k...",
    ".ppp....",
    "........",
    "........",
    "........",
    "........",
    "..PP....",
    "....K.N." ]

theorem other_pawns_white_wins : Forces .white 100 other_pawns :=
  forces_of_text (n := 49) (text := include_str "../lists/other_pawns-white.txt") (by native_decide)

/-! ## Other men

The checker takes any position of chess. This one is from Paul Morphy's Opera Game (Paris 1858), before his 16th move.
White mates in two: Qb8+, Black has to take the queen, Rd8#. So the list has two lines. (Black hasn't moved his king and
his rook yet, but castling can't help him: he is in check from the first move on.) -/

def opera_game : Position := .ofRows .white
  [ "....kb.r",
    "p..n.ppp",
    "....q...",
    "....p.B.",
    "....P...",
    ".Q......",
    "PPP..PPP",
    "..KR...." ]

theorem opera_game_mate_in_two : Forces .white 4 opera_game :=
  forces_of_text (n := 1) (text := "=$+#") (by native_decide)
