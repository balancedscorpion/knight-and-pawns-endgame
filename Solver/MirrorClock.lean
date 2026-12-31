import Solver.Clock

/-! # Mirror images, with the 50-move rule -/

attribute [local irreducible] Board.mirror Square.mirror Board.attacks Board.attacked Board.inCheck Square.all Square.step Position.tries Position.play

namespace Position

theorem result_mirror (p : Position) (m : Move) : p.mirror.result m.mirror = (p.result m).map Position.mirror := by
  simp only [result]
  rw [play_mirror]
  have e : (p.play m).mirror.board.inCheck p.mirror.turn = (p.play m).board.inCheck p.turn := Board.inCheck_mirror _ _
  rw [e]
  split <;> rfl

theorem fresh_mirror (p : Position) (m : Move) : p.mirror.fresh m.mirror = p.fresh m := by
  have a := p.board_mirror m.start
  have b := p.board_mirror m.goal
  show (decide (p.mirror.board[m.start.mirror] = some ⟨p.turn, .pawn⟩) || decide (p.mirror.board[m.goal.mirror] ≠ none)) = _
  rw [a, b]; rfl

end Position

namespace Clocked

def mirror (p : Clocked) : Clocked := ⟨p.pos.mirror, p.clock⟩

theorem mirror_mirror (p : Clocked) : p.mirror.mirror = p := by
  obtain ⟨p, c⟩ := p; simp only [mirror, Position.mirror_mirror]

theorem mem_mirror {p q : Clocked} (h : q ∈ Game.moves p) : q.mirror ∈ Game.moves p.mirror := by
  obtain ⟨lt, m, hm, hr, hc⟩ := mem_moves.1 h
  refine mem_moves.2 ⟨lt, m.mirror, Position.mem_tries hm, ?_, ?_⟩
  · show p.pos.mirror.result m.mirror = some q.pos.mirror
    rw [Position.result_mirror, hr]; rfl
  · show q.clock = if p.pos.mirror.fresh m.mirror then 0 else p.clock + 1
    rw [Position.fresh_mirror]; exact hc

theorem mem_of_mirror {p q : Clocked} (h : q ∈ Game.moves p.mirror) : q.mirror ∈ Game.moves p := by
  have := mem_mirror h; rwa [mirror_mirror] at this

theorem nil_mirror {p : Clocked} (h : Game.moves p = []) : Game.moves p.mirror = [] := by
  apply List.eq_nil_iff_forall_not_mem.2; intro q hq
  have := mem_of_mirror hq; rw [h] at this; cases this

theorem empty_mirror (p : Position) : p.mirror.moves.isEmpty = p.moves.isEmpty := by
  apply Bool.eq_iff_iff.2
  simp only [List.isEmpty_iff]
  exact ⟨fun h => by have := Position.moves_mirror_nil h; rwa [Position.mirror_mirror] at this, Position.moves_mirror_nil⟩

theorem check_mirror (p : Clocked) : Game.check p.mirror = Game.check p := by
  show (p.pos.mirror.board.inCheck p.pos.turn && (decide (p.clock < 100) || p.pos.mirror.moves.isEmpty)) = (p.pos.board.inCheck p.pos.turn && (decide (p.clock < 100) || p.pos.moves.isEmpty))
  rw [empty_mirror]; congr 1; exact Board.inCheck_mirror _ _

theorem forces_mirror {c : Side} : ∀ {n : Nat} {p : Clocked}, Forces c n p → Forces c n p.mirror
  | 0, p, ⟨t, stuck, chk⟩ => ⟨t, nil_mirror stuck, (check_mirror p).trans chk⟩
  | n + 1, p, Or.inl h => Or.inl (forces_mirror h)
  | n + 1, p, Or.inr (Or.inl ⟨t, q, hq, f⟩) => Or.inr (Or.inl ⟨t, q.mirror, mem_mirror hq, forces_mirror f⟩)
  | n + 1, p, Or.inr (Or.inr ⟨t, ne, all⟩) => Or.inr (Or.inr ⟨t,
      fun e => ne (by have := nil_mirror (p := p.mirror) e; rwa [mirror_mirror] at this),
      fun q hq => by have := forces_mirror (all q.mirror (mem_of_mirror hq)); rwa [mirror_mirror] at this⟩)

/-- Theorem 7 with the 50-move rule. -/
theorem wins_mirror {c : Side} {p : Clocked} (h : Wins c p.mirror) : Wins c p := by
  obtain ⟨n, h⟩ := h
  exact ⟨n, by have := forces_mirror h; rwa [mirror_mirror] at this⟩

end Clocked
