# King, knight and two pawns against king and up to three pawns

White: king e1, knight on g1 or b1, two pawns anywhere on rank 2.
Black: king e8, at most three pawns anywhere on rank 7. White is to move, and the 50-move rule is played.

There are 2,604 such formations of the pawns. Here each of them is settled, for both squares of the knight, with a proof in Lean 4:
**White wins all of them, except for five, and those five are draws.** (`any_files` in `AnyFiles.lean`)

| Knight | White's pawns | Black's pawns | Result |
|---|---|---|---|
| g1 | a2 c2 | a7 b7 h7 | draw |
| g1 | a2 c2 | b7 c7 h7 | draw |
| g1 | d2 f2 | a7 e7 h7 | draw |
| b1 | c2 e2 | a7 d7 h7 | draw |
| b1 | f2 h2 | a7 g7 h7 | draw |
| g1 or b1 | everything else | everything else, three at most | White wins |

So White always wins if Black has at most two pawns (`two_black_pawns`), or if Black's pawns stand within six neighboring files (`six_files`).

**What the proof relies on.** There is no `sorry` and no assumption about chess beyond the rules in `Proof/Rules.lean`. The general theorems, 1 to 18 below, need only Lean's three usual axioms.
But the calculations are too long for Lean's kernel. Lean runs them as compiled programs (`native_decide`), so for these you also have to trust **Lean's compiler**. `any_files` uses 125 such runs, and
`#print axioms any_files` lists them. As it stands, the kernel alone can't check this proof. Section 12 has the details.

**To check it again,** install [Lean](https://lean-lang.org) and run

* `lake build` for the general theorem below. It takes 6 to 16 minutes on a computer with 14 cores, depending on what else it is doing.
* `LEAN_NUM_THREADS=2 lake build AnyFiles` for the 2,604 formations. It takes four to six hours on the same computer when it's busy, and up to 50 GB of memory. More than half of both is for one of the draws.
  The setting has only two files checked at a time. Without it, Lean starts many at once, and even 96 GB of memory might not be enough.

**Where it started.** One position, called Level 9 in the files. White: king e1, knight g1, pawns d2 and e2. Black: king e8, pawns c7, d7 and e7. White is to move.
White forces checkmate by move 50 at the latest. (`level9_won`)

**The general theorem.** White: king and knight anywhere on ranks 1 to 4, pawns on d2 and e2.
Black: king anywhere on ranks 5 to 8, and no, one, two or three pawns, anywhere on the eight squares c6 to f6 and c7 to f7.
If the position is legal and White is to move, White forces checkmate by move 50 at the latest. (`white_wins`)

That is one theorem about 2,233,676 positions. Level 9 is one of them.

**Any placement at all.** The pawns, the kings and the knight can stand anywhere. A solver looks for a win, and Lean has a proof that it is right whenever it finds one.
So each further position takes one line. (`wins_of_whiteWins`)

The method works for any position of chess, and for all three results. With the same pawns and White's king on e1:

| Knight | Black's king | Result | In Lean |
|---|---|---|---|
| g1 | e8 | White wins | `level9_won` |
| a8 | d8 | draw: the knight only gets a pawn for itself | `drawn_example` |
| h8 | g7 | Black wins: the knight is lost for nothing | `lost_example` |


## 1. What has to be proven

A *position* is a board, the side to move, and whether a pawn can be taken in passing. The rules say where the moves lead.
Side *c* **forces checkmate within n half-moves** in a position *p* if

* the other side is to move and is checkmated, or
* *n* > 0, *c* is to move, and some move leads to a position in which *c* forces checkmate within *n* − 1 half-moves, or
* *n* > 0, the other side is to move, it has a move, and every move leads to such a position.

*c* **wins** *p* if this holds for some *n*. The position is **drawn** if neither side wins it.


## 2. A list that proves a win

**Theorem 1.** Let *S* be a list of positions, each with a number. Suppose that for every position in *S*

* if *c* is to move, some move leads to a position in *S* with a smaller number,
* if the other side is to move, it is checkmated, or it has a move and every move leads to a position in *S* with a smaller number.

Then *c* forces checkmate in every position of *S*, within as many half-moves as its number says.

*Proof.* By induction on the number *n* of the position. If *c* is to move, take the move from the list. It leads to a smaller number,
where *c* forces checkmate by induction, so *c* does it here with one half-move more. If the other side is to move and isn't checkmated,
every move leads to a smaller number, and the same holds. For *n* = 0 there is no smaller number, so the other side is checkmated. ∎

A wrong move in the list can't slip through, and neither can playing in circles: the numbers keep falling.


## 3. A list that proves that a side doesn't lose

**Theorem 2.** Let *S* be a list of positions. Suppose that for every position in *S*

* if *c* is to move, *c* is stalemated or has a move that leads to a position in *S*,
* if the other side is to move, every move leads to a position in *S*.

Then the other side can't force checkmate in any position of *S*.

*Proof.* Suppose it could. Take a position of *S* where it needs the smallest number *n* of half-moves. If *n* = 0, *c* is to move and checkmated,
but in *S* side *c* is stalemated or has a move. If *n* > 0, one half-move leads to a position where the other side needs at most *n* − 1:
its own best move if it is to move, and any move of *c* otherwise, so also the move from the list. That position is in *S* again, but *n* was the smallest. ∎

**A draw** is proven by two such lists, one for each side.


## 4. Why this is enough for every position

**Theorem 3.** *c* wins a position exactly if there is a list as in Theorem 1 that contains it.
*c* doesn't lose it exactly if there is a list as in Theorem 2 that contains it.

*Proof.* Take all positions that *c* wins, each with the smallest number of half-moves it needs. That is a list as in Theorem 1.
Take all positions that the other side doesn't win. That is a list as in Theorem 2: if *c* is to move and has no move, it isn't checkmated, so it is stalemated.
If it has moves and every one of them led to a win for the other side, the other side would already win here,
because there are only finitely many moves and the largest number would do for all of them. ∎

**Theorem 4.** Every position is won for White, won for Black or drawn, and only one of these.

So whatever the result of a position is, it has a proof of this kind. The only question is how long the list gets.

Theorems 1 to 4 don't use anything about chess. They hold for every game for two in which the players take turns and each position has finitely many moves.


## 5. How Lean checks a list

A line of a list has a position with *c* to move, the move that *c* plays, and how many more moves it takes at most.
To check a line, Lean plays the move, goes through all legal answers, and finds each one in the list with a smaller number, or it is checkmate.
It looks one move ahead and no further. (In the Lean files, such a list with its moves is called a *book*.)

**Theorem 5.** If every line passes, *c* forces checkmate in every position of the list.

**Theorem 6.** The same check without the numbers: if every line passes, *c* doesn't lose any position of the list.

Both are Theorems 1 and 2 with the positions after *c*'s moves added.

**Theorem 7.** A position and its mirror image (a-file and h-file swapped, and so on) have the same result. So one line stands for two positions.

*Proof.* The mirror image of a legal move is a legal move of the mirror image, and check stays check. The rest is induction. ∎

It doesn't matter how a list was found. A wrong one doesn't pass.


## 6. The general theorem

`lists/general.txt` has a line for each of 8,453,550 positions. Lean goes through all of them, and every line passes.
Then it goes through all 2,233,676 legal positions of the general theorem (`number_of_cases`) and finds each one, or its mirror image, in the list
with fewer than 50 more moves to go. Theorem 5 does the rest. ∎

How White wins in this list (the shares are a count over the list, not a part of the proof):

1. The pawns stay at home. Only in 0.9 % of the positions does a white pawn step ahead while Black still has a pawn.
2. King and knight win Black's pawns. In 92 % of the positions the move is one of theirs. In 99 % the knight is still there.
3. When Black's last pawn is gone, a white pawn walks and becomes a queen.
4. King and queen give checkmate.

The 50-move rule and the rule about repeated positions can't save Black: counted from the position, it takes 50 moves at most, and because the numbers keep falling, no position comes up twice.


## 7. How to prove another position

If White is to move and should win, the solver from section 8 is the quickest way. A list takes longer, but it also works for draws and lost positions, and it gives the number of moves.

White may have a king, a knight or none, and up to two pawns, Black a king and up to three pawns. They can stand anywhere, and either side may be to move.

```
search/build.sh
search/bin/place "4k3/1ppp4/8/8/8/8/2PP4/4K1N1 w - - 0 1" lists/other_pawns
```

This says whether the position is won, drawn or lost, writes the list or lists, and prints the theorem for Lean.
Copy that into `Results/Examples.lean` and run `lake build`. The example above is there already, as `other_pawns_white_wins`.

If the program can't settle a position, it says so.

For other pieces, only the search has to be written anew. The theorems and the checker take any men (`Proof/Any.lean`).
An example is Morphy's Opera Game, with all kinds of men on the board and mate in two: the list has two lines, four signs in all (`opera_game_mate_in_two`).
There are two limits: castling isn't part of the rules here, and a list has room for wins of up to 255 moves.


## 8. A solver with a proof

A list has a line for every position that can come up. For pawns on any files that gets out of hand: there are thousands of placements of the pawns.
So here Lean doesn't check a list. It runs a solver that finds the wins itself, and there is a proof that the solver is right.

**The 50-move rule** is part of the game now. A position comes with a clock: how many half-moves ago the last pawn moved or the last man was taken.
At 100 half-moves the game is drawn, unless the last one gave checkmate.

**Theorem 8.** What a side can force although the 50-move rule is played, it can force without that rule. (`Clocked.wins`)

**How the solver works.** It takes one placement of the pawns at a time, the ones furthest ahead first. For each pair of squares of the two kings it keeps a set of squares:
those where White's knight can stand so that White certainly wins. (After a pawn has become a queen, it's the queen's squares.)
There are two such tables, one for each side to move. They start with the checkmates, and with the captures and pawn moves that lead to a placement that is solved already.
Then it goes round after round:

* Black to move: White wins if every legal move of Black's leads to a win for White, and Black isn't stalemated.
* White to move: White wins if one of his moves leads to such a position.

It stops when nothing new turns up, after 49 rounds at the latest. A round is a move by each side, so the clock never gets in the way.

**It only counts what is certain.** If a black pawn becomes a new man, White has to take him at once. White gets only one queen. A plan says how far White's pawns may go early on,
and where the knight may stand when a pawn becomes a queen. Whatever is outside of the plan counts as a failure. So the solver's "no" only means that it found no win.

**Theorem 9.** Whatever the plan is: if the solver says that White wins, White wins, although the 50-move rule is played. (`Solve.wins_true`)

*Proof.* By induction over the rounds: a position that is marked in round *n* is won even if the clock already stands at 99 − 2*n* (with Black to move, at 98 − 2*n*).
For Black to move this needs every legal move of Black's, and there are only four kinds: a step of the king, a step of a pawn, two steps of a pawn, and a capture.
For each kind the solver looks at the position after it, or it is illegal because the king would be in check. A capture and a pawn move set the clock back to 0,
and lead to a placement of the pawns that was solved before. ∎

**Theorem 10.** The same for any position with White's king, his knight and pawns against Black's king and pawns, given as a picture. (`wins_of_whiteWins`)

**Where the solver finds nothing,** a list can help it. It's a list as in section 2, with a move for each position, but a line may also end in a position that the solver knows.

**Theorem 11.** If every line of such a list passes, White wins each of its positions, although the 50-move rule is played. (`Tree.wins`)

*Proof.* As for Theorem 1. The numbers say how many moves it takes at most until a pawn moves or a man is taken. After that they may start again,
because that can't go on forever. The list gets 23 moves for this and the solver 24, so together they stay below 50. ∎

**Theorem 12.** The same as a program: if it says yes to a list, White wins the positions that it was asked about. (`listWins_true`)

To ask about a position:

```
lake exe ask "4k3/5p2/3p4/2p5/1P6/P7/8/4K1N1 w - - 0 1"
```

If the solver finds a win, this prints the theorem for Lean, ready to copy. `AnyFiles/Examples.lean` has some.


## 9. Pawns on any files

There are 28 ways to put White's two pawns on the eight files, and 93 ways to put at most three black pawns on them. That makes 2,604 formations, and two places for the knight.
Mirror images come for free (Theorem 7, with the clock `Clocked.wins_mirror`).

* For nearly all of them the solver finds the win. Lean went through them in 105 parts, one in each file `AnyFiles/A01.lean` to `D25.lean`.
* For 27 the solver alone finds nothing. There the win is shown by a list (`AnyFiles/Wins/`).
* Five are draws (`AnyFiles/Draws/`, section 10).

| Black's pawns | Formations | White wins, knight on g1 | White wins, knight on b1 |
|---|---|---|---|
| two at most | 1,036 | all | all |
| three within six neighboring files | 1,120 | all | all |
| three, spread over seven files | 280 | 279 | 280 |
| three, among them the a-pawn and the h-pawn | 168 | 166 | 166 |
| **together** | **2,604** | **2,601** | **2,602** |

**How White wins.** For 2,005 of the 2,604 formations (knight on g1) the simplest plan was enough: White's pawns don't step ahead until Black has no pawn left.
In the others, White's pawns help earlier.

**The public endgame tables** agree as far as they go. They call three of the five draws, too: those with a2 c2 or f2 h2. About the other two, and about the 27 wins that need a list,
they know nothing certain.


## 10. How a draw is proven

A list as in section 3 would need a line for every position that can come up, and here that's far too many. So Lean works with tables, as in section 8, but the other way round:
a table says where Black *holds*, that is, where White doesn't win. It belongs to one placement of the pawns and says which men are left besides.
For each pair of squares of the two kings it has a set of squares for one of the other men.

The proof is a list of tables. It only says which ones are needed, in which order, and on which squares of Black's king. Lean fills each table in: it starts with everything claimed,
and takes away what fails until nothing fails any more. Then a second program looks at every claim once more, and only this one has to be right:

* White to move: whatever he does, the position after it is claimed as well, or Black has a good answer at once, such as taking the man that has just been made.
* Black to move: he has a move to a position that is claimed, or he is stalemated.

The tables know no more than two white men besides the king and the pawns. If White gets a third one, they give up on Black. If Black gets a second queen, she stays on the square where she was made:
she stands in the way, she attacks, and she can be taken, but she doesn't move until the first one is gone. That only makes it harder for Black to hold. So the tables may claim too little, but never too much.

**Theorem 13.** If every claim passes, White wins none of the positions that are claimed. (`Claims.Keeps.holds`)

*Proof.* As for Theorem 2: White never gets out of the claimed positions, and none of them is checkmate. ∎

**Theorem 14.** The tables don't have to be there at the same time. Each one has two halves, one for each side to move,
and each half can be thrown away as soon as no other table needs it. (`Shelf.run_holds`)

Without this it wouldn't work. For the last draw, c2 e2 against a7 d7 h7, Lean makes 211,524 tables, 482 GB in all, but never has more than 31 GB of them at a time.
The biggest ones, 1,466 of them, are about White's knight and a second man, a queen or another knight, against Black's queen. Each of them answers two billion questions.
The list says how long each half is needed. If it's wrong there, a claim fails, or it is lost and can't be used any more. Either way Lean can only say no.

**Theorem 15.** Turn the board around and swap the colors: Black wins the new position exactly if White wins the old one. (`wins_flip`)

So the same program also shows that Black doesn't win, and that makes it a draw.

**Theorems 16 and 17.** If the program says yes to a list, White doesn't win. (`Shelf.holds_true`) If it says yes to two lists, one for each color, the formation is a draw. (`drawn_of_runs`)

**Theorem 18.** If each formation has a proof, by the solver, by a list or as a draw, then nothing is left open. (`verdicts`)
That none is missing is checked, too (`nothing_missing`, `draws_covered`).


## 11. How far it carries over

These numbers are from the search programs. Lean hasn't checked them. What Lean has checked is in section 9.

**Pawns anywhere,** the pieces at home (Ke1, Ng1, Ke8), White to move. Random placements of two white and three black pawns. The plan lets White's pawns go ahead at any time, and become a queen once Black has two pawns or fewer:

| White's pawns | Black's pawns | Placements tried | Win found |
|---|---|---|---|
| ranks 2 to 4 | ranks 5 to 7 | 150 | 146 |
| ranks 2 to 7 | ranks 2 to 7 | 150 | 92 |

In the second row, a black pawn is often only a step or two from becoming a queen.

**Level 9's pawns, both kings and the knight anywhere on the board,** White to move, 151,130 legal positions:

| Result | Positions | |
|---|---|---|
| White wins | 138,737 | 91.8 % |
| draw | 4,857 | 3.2 % |
| Black wins | 59 | 0.04 % |
| White doesn't lose, but a win isn't ruled out | 7,376 | 4.9 % |
| White doesn't win, but a loss isn't ruled out | 66 | 0.04 % |
| open | 35 | 0.02 % |

In all 59 lost positions White's knight is caught: in 51 of them Black takes it on his first move, in the other 8 it is shut in on h8.
With each king in its own half and the knight on ranks 1 to 6, White wins all 35,090 positions.

**Other pawns,** each king in its own half and White's knight on ranks 1 to 4, about 23,500 positions each. The number says in how many of them no win was found:

| White | Black | No win found |
|---|---|---|
| c2 d2 | b7 c7 d7 | 0 |
| c2 d2 | c7 d7 e7 | 0 |
| d2 e2 | c6 d6 e6 | 0 |
| d3 e3 | c7 d7 e7 | 4 |
| b2 c2 | b7 c7 d7 | 6 |
| b2 c2 | a7 b7 c7 | 11 |
| c2 e2 | c7 d7 e7 | 92 |
| d2 e2 | b7 c7 d7 | 100 |
| a2 b2 | a7 b7 c7 | 319 |
| a2 h2 | c7 d7 e7 | 2,999 |
| d2 e2 | a7 b7 c7 | 7,839 |
| d2 e2 | a7 d7 h7 | 19,243 |

Near the center it carries over almost without exceptions. The further the pawns are apart, or out at the edge, the more exceptions there are.
"No win found" doesn't mean that there is none: the search only counts wins that are certain by its own simple rules.


## 12. What the proof rests on

* **The rules of chess** in `Proof/Rules.lean`. This is the file to read closely. `lake exe rules` compares it with another chess program, python-chess:
  100 positions with all kinds of men, 846,888 games of three half-moves, no difference.
  Castling is left out, because the positions of the general theorem have no rook to start with, and in the Opera Game it can't help Black.
  In the lists, repetition and the 50-move rule are left out for the reason in section 6. They could only add draws, so the drawn example stays a draw with them, too.
* **The 50-move rule** in `Solver/Clock.lean`, for the wins in sections 8 and 9. The same comparison, with the clock at 97, 98 or 99 half-moves: 1,275,292 games, no difference.
  Repetition is left out there, too. It can't help Black: if White can win at all, he can win without ever coming back to the same position.
  The draws are proven without either rule, and they stay draws with them. (`draws_with_the_clock`)
* **Lean's kernel** for the theorems, and also **Lean's compiler** for the lists, the solver and the tables. They are too long for the kernel alone, so Lean runs the program (`native_decide`).
  `lake build` prints what each theorem rests on. Theorems 1 to 18 only need Lean's usual axioms.
* **Not the search.** The lists were found by search programs, and the plans in `AnyFiles/` by trial. A wrong list or a bad plan can only make Lean say no.


## 13. How the big list was made

```
search/build.sh
search/bin/general big.txt 5
search/bin/shorten lists/general.txt all 0 14 49 big.txt
```

The first program works backwards from checkmate, for one placement of the pawns after the other. Then it writes a list with one move for every position that can come up,
and tries to keep the list short: a position that many ways lead to is cheap, a position that is needed only once is expensive.
Five rounds took 40 minutes. The second program takes away another 5 % in 4 minutes.


## 14. Files

| | |
|---|---|
| `Proof/Game.lean` | won, drawn, lost, and Theorems 1 to 4 |
| `Proof/Rules.lean` | the rules of chess |
| `Proof/Mirror.lean` | Theorem 7 |
| `Proof/Book.lean` | the checker, Theorems 5 and 6 |
| `Proof/Load.lean` | reads a list from a text: two numbers for each position, the move and how many more it takes |
| `Proof/Any.lean` | what a list proves about one position |
| `Proof/General.lean` | what the general theorem says, and what has to be checked for it |
| `Results/` | the results with lists |
| `Solver/Clock.lean` | the 50-move rule and Theorem 8 |
| `Solver/Program.lean`, `Order.lean` | the solver |
| `Solver/Words.lean` to `Sound.lean`, `Solved.lean` | the proof that it's right, Theorem 9 |
| `Solver/Place.lean` | Theorem 10, and what `AnyFiles` says |
| `Further/Lists.lean`, `Listed.lean` | lists that end where the solver takes over, Theorems 11 and 12 |
| `Further/Quick.lean`, `Sight.lean`, `Scene.lean` | for the draws: few men on the board, who sees whom, and what a move changes |
| `Further/Tables.lean` | what a table for a draw says, and what has to be checked |
| `Further/Duel.lean`, `Solo.lean`, `Two.lean`, `Draw.lean` | the proof that this check is enough, Theorem 13 |
| `Further/Grow.lean`, `Shelf.lean`, `Swift.lean`, `Pairs.lean`, `Waits.lean` | the check of one table, and a quick version of it |
| `Further/Make.lean` | fills the tables in; nothing has to be proven about that |
| `Further/Run.lean`, `Read.lean` | one table after the other, from a list: Theorems 14 and 16 |
| `Further/Flip.lean`, `Bare.lean`, `Halves.lean`, `Verdict.lean` | Theorems 15, 17 and 18 |
| `AnyFiles.lean` | the results for pawns on any files |
| `AnyFiles/` | what the solver was asked, in 105 parts, and three examples with pawns elsewhere |
| `AnyFiles/Wins/`, `AnyFiles/Draws/` | the wins that need a list, and the draws |
| `Ask.lean` | asks about one position |
| `lists/` | the lists |
| `search/` | the programs that found the lists (C++): `general` and `shorten` for the big one, `place` for the others |
| `search/further/` | the programs that found the lists for the draws (`draw.sh`) and for the 27 wins (`wins`). They are working tools and hard to read. Nothing depends on them |
| `test/` | the comparison of the rules, without and with the 50-move rule |


## 15. Author and license

Jamie Martin, 2026. The Lean files and the search programs were written with Claude, an AI model by Anthropic. The license is MIT, see `LICENSE`.
