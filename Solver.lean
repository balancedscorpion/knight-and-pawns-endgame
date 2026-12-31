import Solver.Words        -- sets of squares as numbers with 64 bits
import Solver.Clock        -- the 50-move rule
import Solver.MirrorClock  -- mirror images, with the 50-move rule
import Solver.Setup        -- pawns that stand still, two kings and White's third man
import Solver.Boards       -- the board after a move, and check
import Solver.Moves        -- every move of Black's is one of four kinds
import Solver.Program      -- the solver itself
import Solver.Order        -- in which order it goes through the pawn structures
import Solver.White        -- what it counts as a win with White to move is one
import Solver.Black        -- the same with Black to move
import Solver.Sound        -- and it stays true, round after round
import Solver.Solved       -- Theorem 9: if the solver says that White wins, White wins
import Solver.Place        -- the same in plain words: where the kings, the knight and the pawns stand
