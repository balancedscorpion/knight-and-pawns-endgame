import Proof.Mirror

/-!
# The 50-move rule

The game is drawn once 50 moves by each side have gone by without a pawn move and without a capture, unless the last of them gave checkmate.
Here that is part of the game: a position comes with a clock that counts the half-moves since then.
Whatever a side can force with the clock, it can force without it (`Clocked.wins`).
-/

open Game

structure Clocked where
  pos : Position
  /-- How many half-moves ago the last pawn moved or the last man was taken. -/
  clock : Nat

/-- Does a pawn move, or is a man taken? Then the clock starts again. -/
def Position.fresh (p : Position) (m : Move) : Bool := p.board[m.start] = some ⟨p.turn, .pawn⟩ || p.board[m.goal] ≠ none

namespace Clocked

def after (p : Clocked) (m : Move) : Option Clocked :=
  (p.pos.result m).map fun q => ⟨q, if p.pos.fresh m then 0 else p.clock + 1⟩

/-- When the clock has reached 100 half-moves, the game is over. -/
def moves (p : Clocked) : List Clocked := if p.clock < 100 then p.pos.tries.filterMap p.after else []

end Clocked

/-- Checkmate counts, even if the clock reaches 100 with it. -/
instance : Game Clocked where
  turn p := p.pos.turn
  moves := Clocked.moves
  check p := p.pos.board.inCheck p.pos.turn && (p.clock < 100 || p.pos.moves.isEmpty)

namespace Clocked

theorem mem_moves {p q : Clocked} : q ∈ moves p ↔ p.clock < 100 ∧ ∃ m ∈ p.pos.tries, p.pos.result m = some q.pos ∧ q.clock = if p.pos.fresh m then 0 else p.clock + 1 := by
  unfold moves
  split
  · rename_i h
    simp only [List.mem_filterMap, h, true_and, after, Option.map_eq_some_iff]
    constructor
    · rintro ⟨m, hm, r, hr, rfl⟩; exact ⟨m, hm, hr, rfl⟩
    · rintro ⟨m, hm, hr, hc⟩; exact ⟨m, hm, q.pos, hr, by rw [← hc]⟩
  · rename_i h; simp [h]

theorem pos_mem {p q : Clocked} (h : q ∈ Game.moves p) : q.pos ∈ Game.moves p.pos := by
  obtain ⟨_, m, hm, hr, _⟩ := mem_moves.1 h
  exact List.mem_filterMap.2 ⟨m, hm, hr⟩

theorem mem_pos {p : Clocked} {q : Position} (lt : p.clock < 100) (h : q ∈ Game.moves p.pos) : ∃ c, (⟨q, c⟩ : Clocked) ∈ Game.moves p := by
  obtain ⟨m, hm, hr⟩ := List.mem_filterMap.1 h
  exact ⟨_, mem_moves.2 ⟨lt, m, hm, hr, rfl⟩⟩

theorem nil_of_nil {p : Clocked} (lt : p.clock < 100) (h : Game.moves p = []) : Game.moves p.pos = [] := by
  apply List.eq_nil_iff_forall_not_mem.2; intro q hq
  obtain ⟨c, hc⟩ := mem_pos lt hq; rw [h] at hc; cases hc

/-- **Theorem 8.** What a side can force although the 50-move rule is played, it can force without that rule. -/
theorem forces {c : Side} : ∀ {n : Nat} {p : Clocked}, Forces c n p → Forces c n p.pos
  | 0, p, ⟨t, stuck, chk⟩ => by
    have chk : (p.pos.board.inCheck p.pos.turn && (decide (p.clock < 100) || p.pos.moves.isEmpty)) = true := chk
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.isEmpty_iff] at chk
    exact ⟨t, chk.2.elim (fun lt => nil_of_nil lt stuck) id, chk.1⟩
  | n + 1, p, Or.inl h => Or.inl (forces h)
  | n + 1, p, Or.inr (Or.inl ⟨t, q, hq, f⟩) => Or.inr (Or.inl ⟨t, q.pos, pos_mem hq, forces f⟩)
  | n + 1, p, Or.inr (Or.inr ⟨t, ne, all⟩) => by
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ ne
    have lt := (mem_moves.1 hq).1
    refine Or.inr (Or.inr ⟨t, fun e => ?_, fun r hr => ?_⟩)
    · have := pos_mem hq; rw [e] at this; cases this
    · obtain ⟨c, hc⟩ := mem_pos lt hr; exact forces (all _ hc)

theorem wins {c : Side} {p : Clocked} : Wins c p → Wins c p.pos := fun ⟨n, h⟩ => ⟨n, forces h⟩

end Clocked

/-! ## One move further -/

variable {P : Type} [Game P]

theorem wins_of_move {c : Side} {p q : P} (t : turn p = c) (hq : q ∈ moves p) : Wins c q → Wins c p :=
  fun ⟨n, h⟩ => ⟨n + 1, Or.inr (Or.inl ⟨t, q, hq, h⟩)⟩

theorem wins_of_all {c : Side} {p : P} (t : turn p ≠ c) (all : ∀ q ∈ moves p, Wins c q) (ok : moves p ≠ [] ∨ check p = true) : Wins c p := by
  by_cases e : moves p = []
  · exact ⟨0, t, e, ok.resolve_left fun ne => ne e⟩
  · obtain ⟨n, h⟩ := all_within _ all
    exact ⟨n + 1, Or.inr (Or.inr ⟨t, e, h⟩)⟩
