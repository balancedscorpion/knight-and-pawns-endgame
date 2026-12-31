import Solver.Place

/-! # Pawns anywhere: one line for each position

`lake exe ask` printed these theorems. -/

open Solve

/-- Pawns that have already gone ahead. -/
def example1 : Position := .ofRows .white
  [ "....k...",
    ".....p..",
    "...p....",
    "..p.....",
    ".P......",
    "P.......",
    "........",
    "....K.N." ]

theorem example1_won : Wins .white (⟨example1, 0⟩ : Clocked) := wins_of_whiteWins (plan 1 2 0 center) example1 (by native_decide)

/-- Pawns far apart, on both sides of the board. -/
def example2 : Position := .ofRows .white
  [ "....k...",
    "p......p",
    "........",
    "...p....",
    "........",
    "..P.....",
    "......P.",
    "....K.N." ]

theorem example2_won : Wins .white (⟨example2, 0⟩ : Clocked) := wins_of_whiteWins (plan 2 2 1 center) example2 (by native_decide)

/-- Doubled pawns, and the pieces somewhere else. -/
def example3 : Position := .ofRows .white
  [ "........",
    "p.k.....",
    "p.......",
    "....p...",
    "......P.",
    "..N.....",
    "P.......",
    "......K." ]

theorem example3_won : Wins .white (⟨example3, 0⟩ : Clocked) := wins_of_whiteWins (plan 1 2 0 center) example3 (by native_decide)

/-- Without the 50-move rule it's won as well. -/
example : Wins .white example3 := Clocked.wins example3_won
