import Further.Lists    -- Theorem 12: a list of moves, where the solver alone doesn't find a win
import Further.Listed   -- the same for the starting formations
import Further.Bare     -- a bare king never wins
import Further.Sight    -- who sees whom
import Further.Scene    -- few men of White's, one man and pawns of Black's: what a move changes
import Further.Tables   -- what the tables for a draw say, and what has to be checked
import Further.Duel     -- that this is enough: Black has a queen or a knight
import Further.Solo     -- Black has only his king and his pawns
import Further.Two      -- and White has two men besides
import Further.Draw     -- Theorem 13: what the tables claim is true
import Further.Grow     -- more claims don't hurt
import Further.Shelf    -- tables that are really there, and the check of one table
import Further.Swift    -- the same check, but quicker
import Further.Pairs    -- the same where White has two men
import Further.Waits    -- and where Black waits before he makes a queen
import Further.Make     -- fills the tables in
import Further.Run      -- Theorem 14: one table after the other
import Further.Flip     -- Theorem 15: the colors swapped
import Further.Read     -- Theorem 16: the lists of tables
import Further.Halves   -- Theorem 17: a draw in two halves
import Further.Verdict  -- Theorem 18: every formation is won, or it's one of the draws
