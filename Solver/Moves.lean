import Solver.Boards

/-! # Which moves there are in these positions -/

namespace Solve

open Men Position

theorem play_plain (p : Position) (s t : Square) (x : Man) : p.play { start := s, goal := t, man := x } = ⟨go p.board s t x, p.turn.other, none⟩ := rfl

/-- A legal move in the game with the clock. -/
theorem mem_moves_of {p : Position} {c : Nat} {m : Move} {q : Position} (lt : c < 100) (hm : m ∈ p.tries) (hq : p.play m = q) (legal : q.board.inCheck p.turn = false) :
    (⟨q, if p.fresh m then 0 else c + 1⟩ : Clocked) ∈ Game.moves (⟨p, c⟩ : Clocked) := by
  refine Clocked.mem_moves.2 ⟨lt, m, hm, ?_, rfl⟩
  simp only [Position.result, hq, legal, Bool.false_eq_true, ite_false]

/-! ## Moves that can be made -/

section
variable {p : Position} {c : Nat} {s t : Square}

/-- A king, a knight or a queen moves. -/
theorem piece_move {x : Man} (lt : c < 100) (hs : p.board[s] = some x) (side : x.side = p.turn) (np : x.kind ≠ .pawn)
    (ht : t ∈ p.board.attacks x s) (free : ∀ y, p.board[t] = some y → y.side ≠ p.turn) (legal : (go p.board s t x).inCheck p.turn = false) :
    (⟨⟨go p.board s t x, p.turn.other, none⟩, if p.board[t] = none then c + 1 else 0⟩ : Clocked) ∈ Game.moves (⟨p, c⟩ : Clocked) := by
  have hm : ({ start := s, goal := t, man := x } : Move) ∈ p.tries := by
    refine List.mem_flatMap.2 ⟨s, Square.mem_all s, ?_⟩
    simp only [hs, side, ne_eq, not_true_eq_false, ite_false, np]
    refine List.mem_filterMap.2 ⟨t, ht, ?_⟩
    cases h : p.board[t] with
    | none => rfl
    | some y => simp only [free y h, ite_false]
  have := mem_moves_of lt hm (play_plain p s t x) legal
  have e : p.fresh { start := s, goal := t, man := x } = decide (p.board[t] ≠ none) := by
    have : p.board[s] ≠ some ⟨p.turn, .pawn⟩ := by rw [hs]; rintro h; cases h; exact np rfl
    simp only [Position.fresh, this, decide_false, Bool.false_or]
  rw [e] at this
  by_cases h : p.board[t] = none <;> simpa [h] using this

theorem pawn_tries {m : Move} (hs : p.board[s] = some ⟨p.turn, .pawn⟩) (hm : m ∈ p.pawnMoves s) : m ∈ p.tries := by
  refine List.mem_flatMap.2 ⟨s, Square.mem_all s, ?_⟩
  simp only [hs, ne_eq, not_true_eq_false, ite_false, ite_true]; exact hm

/-- A pawn steps ahead or takes. On its last rank it becomes `x`, elsewhere `x` is the pawn. -/
theorem pawn_move {x : Man} (lt : c < 100) (hs : p.board[s] = some ⟨p.turn, .pawn⟩) (hx : ({ start := s, goal := t, man := x } : Move) ∈ p.arrive s t)
    (ht : (s.step (0, p.turn.forward) = some t ∧ p.board[t] = none) ∨
      (t ∈ [((-1 : Int), p.turn.forward), (1, p.turn.forward)].filterMap s.step ∧ ∃ y, p.board[t] = some y ∧ y.side ≠ p.turn))
    (legal : (go p.board s t x).inCheck p.turn = false) :
    (⟨⟨go p.board s t x, p.turn.other, none⟩, 0⟩ : Clocked) ∈ Game.moves (⟨p, c⟩ : Clocked) := by
  have hm : ({ start := s, goal := t, man := x } : Move) ∈ p.tries := by
    refine pawn_tries hs ?_
    simp only [pawnMoves, List.mem_append]
    rcases ht with ⟨h1, h2⟩ | ⟨h1, y, h2, h3⟩
    · left; simp only [h1, h2, ite_true, List.mem_append]; exact Or.inl hx
    · right; refine List.mem_flatMap.2 ⟨t, h1, ?_⟩
      simp only [h2, h3, ite_false]; exact hx
  have := mem_moves_of lt hm (play_plain p s t x) legal
  have e : p.fresh { start := s, goal := t, man := x } = true := by simp only [Position.fresh, hs, decide_true, Bool.true_or]
  simpa only [e, ite_true] using this

/-- White's pawn steps two squares ahead, and none of Black's could take it in passing. -/
theorem double_move {u : Square} (turn : p.turn = .white) (lt : c < 100) (hs : p.board[s] = some ⟨.white, .pawn⟩) (home : s.rank = 1)
    (h1 : s.step (0, 1) = some t) (h2 : p.board[t] = none) (h3 : s.step (0, 2) = some u) (h4 : p.board[u] = none)
    (safe : ∀ v : Square, (go p.board s u ⟨.white, .pawn⟩)[v] = some ⟨.black, .pawn⟩ → t ∉ [((-1 : Int), (-1 : Int)), (1, -1)].filterMap v.step)
    (legal : (go p.board s u ⟨.white, .pawn⟩).inCheck .white = false) :
    (⟨⟨go p.board s u ⟨.white, .pawn⟩, .black, none⟩, 0⟩ : Clocked) ∈ Game.moves (⟨p, c⟩ : Clocked) := by
  obtain ⟨b, tn, j⟩ := p
  simp only at turn hs h2 h4 safe legal ⊢; subst turn
  have hm : ({ start := s, goal := u, man := ⟨.white, .pawn⟩, over := some t } : Move) ∈ (⟨b, .white, j⟩ : Position).tries := by
    refine pawn_tries hs ?_
    simp only [pawnMoves, List.mem_append, Side.forward, h1, h2, ite_true, home, Side.home, Int.mul_one, h3, h4]
    exact Or.inl (Or.inr (by simp))
  have play : (⟨b, .white, j⟩ : Position).play { start := s, goal := u, man := ⟨.white, .pawn⟩, over := some t } = ⟨go b s u ⟨.white, .pawn⟩, .black, none⟩ := by
    show (⟨go b s u ⟨.white, .pawn⟩, .black, _⟩ : Position) = _
    congr 1
    show Option.filter _ (some t) = none
    rw [Option.filter_some, ite_eq_right]
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, not_exists, not_and]
    intro v _ hv; exact safe v hv
  have := mem_moves_of lt hm play legal
  have e : (⟨b, .white, j⟩ : Position).fresh { start := s, goal := u, man := ⟨.white, .pawn⟩, over := some t } = true := by simp only [Position.fresh, hs, decide_true, Bool.true_or]
  simpa only [e, ite_true] using this

end

/-! ## What Black can do -/

/-- What a black pawn is after its move to `t`. -/
def Becomes (t : Square) (x : Man) : Prop :=
  (t.rank ≠ 0 ∧ x = ⟨.black, .pawn⟩) ∨ (t.rank = 0 ∧ x.side = .black ∧ x.kind ≠ .king ∧ x.kind ≠ .pawn)

/-- Every move of Black is one of these: with his king, a pawn's step, a pawn's double step, a pawn takes. -/
inductive Black (m : Men) (K k X : Square) (c : Nat) : Clocked → Prop
  | king {t : Square} (near : t ∈ around.filterMap k.step) (free : ∀ y, m.man K k X t = some y → y.side = .white)
      (legal : (go (m.board K k X) k t ⟨.black, .king⟩).inCheck .black = false) :
      Black m K k X c ⟨⟨go (m.board K k X) k t ⟨.black, .king⟩, .white, none⟩, if m.man K k X t = none then c + 1 else 0⟩
  | step {s t : Square} {x : Man} (pawn : mem m.B s = true) (one : s.step (0, -1) = some t) (free : m.man K k X t = none) (hx : Becomes t x)
      (legal : (go (m.board K k X) s t x).inCheck .black = false) : Black m K k X c ⟨⟨go (m.board K k X) s t x, .white, none⟩, 0⟩
  | twice {s t u : Square} {j : Option Square} (pawn : mem m.B s = true) (home : s.rank = 6) (one : s.step (0, -1) = some t) (free : m.man K k X t = none)
      (two : s.step (0, -2) = some u) (free' : m.man K k X u = none)
      (legal : (go (m.board K k X) s u ⟨.black, .pawn⟩).inCheck .black = false) : Black m K k X c ⟨⟨go (m.board K k X) s u ⟨.black, .pawn⟩, .white, j⟩, 0⟩
  | takes {s t : Square} {x y : Man} (pawn : mem m.B s = true) (hit : t ∈ [((-1 : Int), (-1 : Int)), (1, -1)].filterMap s.step)
      (foe : m.man K k X t = some y) (side : y.side = .white) (hx : Becomes t x)
      (legal : (go (m.board K k X) s t x).inCheck .black = false) : Black m K k X c ⟨⟨go (m.board K k X) s t x, .white, none⟩, 0⟩

theorem becomes_of_arrive {b : Board} {j : Option Square} {s t : Square} {mv : Move} (hr : t.rank ≠ 7) (h : mv ∈ (⟨b, .black, j⟩ : Position).arrive s t) :
    ∃ x, mv = { start := s, goal := t, man := x } ∧ Becomes t x := by
  simp only [arrive, hr, or_false] at h
  split at h
  · rename_i e
    obtain ⟨kind, hk, rfl⟩ := List.mem_map.1 h
    refine ⟨_, rfl, Or.inr ⟨e, rfl, ?_, ?_⟩⟩ <;> · rintro rfl; revert hk; decide
  · rename_i e
    rw [List.mem_singleton] at h; exact ⟨_, h, Or.inl ⟨e, rfl⟩⟩

theorem man_black {m : Men} {K k X s : Square} {x : Man} (h : m.man K k X s = some x) (side : x.side = .black) :
    (s = k ∧ x = ⟨.black, .king⟩) ∨ (mem m.B s = true ∧ x = ⟨.black, .pawn⟩) := by
  unfold man third at h; grind

theorem rank_lt (s : Square) : s.rank < 8 := by simp only [Square.rank]; omega

theorem side_white {x : Man} (h : ¬ x.side = .black) : x.side = .white := by
  cases e : x.side with
  | white => rfl
  | black => exact absurd e h

section
attribute [local irreducible] Board.attacks Board.attacked Board.inCheck Square.all Square.step Square.rank

theorem tries_cases {b : Board} {j : Option Square} {mv : Move} (h : mv ∈ (⟨b, .black, j⟩ : Position).tries) :
    ∃ s x, b[s] = some x ∧ x.side = .black ∧ ((x.kind = .pawn ∧ mv ∈ (⟨b, .black, j⟩ : Position).pawnMoves s) ∨
      (x.kind ≠ .pawn ∧ ∃ t ∈ b.attacks x s, mv = { start := s, goal := t, man := x } ∧ ∀ y, b[t] = some y → y.side = .white)) := by
  obtain ⟨s, _, h⟩ := List.mem_flatMap.1 h
  simp only at h
  cases hx : b[s] with
  | none => simp [hx] at h
  | some x =>
    simp only [hx] at h
    by_cases side : x.side = .black
    · refine ⟨s, x, hx, side, ?_⟩
      simp only [side, ne_eq, not_true_eq_false, ite_false] at h
      by_cases pawn : x.kind = .pawn
      · simp only [pawn, ite_true] at h; exact Or.inl ⟨pawn, h⟩
      · simp only [pawn, ite_false] at h
        obtain ⟨t, ht, h⟩ := List.mem_filterMap.1 h
        refine Or.inr ⟨pawn, t, ht, ?_⟩
        cases hy : b[t] with
        | none => simp only [hy, Option.some.injEq] at h; exact ⟨h.symm, by simp⟩
        | some y =>
          simp only [hy] at h
          by_cases own : y.side = .black
          · simp [own] at h
          · simp only [own, ite_false, Option.some.injEq] at h
            exact ⟨h.symm, by rintro _ ⟨⟩; exact side_white own⟩
    · simp [side] at h

theorem pawn_cases {b : Board} {mv : Move} {s : Square} (h : mv ∈ (⟨b, .black, none⟩ : Position).pawnMoves s) :
    (∃ t x, s.step (0, -1) = some t ∧ b[t] = none ∧ Becomes t x ∧ mv = { start := s, goal := t, man := x }) ∨
    (∃ t u, s.rank = 6 ∧ s.step (0, -1) = some t ∧ b[t] = none ∧ s.step (0, -2) = some u ∧ b[u] = none ∧
      mv = { start := s, goal := u, man := ⟨.black, .pawn⟩, over := some t }) ∨
    (∃ t x y, t ∈ b.attacks ⟨.black, .pawn⟩ s ∧ b[t] = some y ∧ y.side = .white ∧ Becomes t x ∧ mv = { start := s, goal := t, man := x }) := by
  simp only [pawnMoves, List.mem_append, Side.forward, Side.home, show (2 : Int) * -1 = -2 from rfl] at h
  rcases h with h | h
  · cases ht : s.step (0, -1) with
    | none => simp [ht] at h
    | some t =>
      have r7 : t.rank ≠ 7 := by have := (step_iff.1 ht).2; have := rank_lt s; simp only at *; omega
      simp only [ht] at h
      by_cases free : b[t] = none
      · simp only [free, ite_true, List.mem_append] at h
        rcases h with h | h
        · obtain ⟨x, e, hx⟩ := becomes_of_arrive r7 h
          exact Or.inl ⟨t, x, rfl, free, hx, e⟩
        · by_cases home : s.rank = 6
          · simp only [home, ite_true] at h
            cases hu : s.step (0, -2) with
            | none => simp [hu] at h
            | some u =>
              simp only [hu] at h
              by_cases free' : b[u] = none
              · simp only [free', ite_true, List.mem_singleton] at h
                exact Or.inr (Or.inl ⟨t, u, home, rfl, free, rfl, free', h⟩)
              · simp only [free', ite_false] at h; cases h
          · simp only [home, ite_false] at h; cases h
      · simp only [free, ite_false] at h; cases h
  · obtain ⟨t, ht, h⟩ := List.mem_flatMap.1 h
    cases hy : b[t] with
    | none => simp [hy] at h
    | some y =>
      simp only [hy] at h
      by_cases own : y.side = .black
      · simp [own] at h
      · simp only [own, ite_false] at h
        have r7 : t.rank ≠ 7 := by
          unfold Board.attacks at ht
          obtain ⟨d, hd, e⟩ := List.mem_filterMap.1 ht
          have := (step_iff.1 e).2; have := rank_lt s
          have : d.2 = -1 := by revert hd; simp only [Side.forward, List.mem_cons, List.not_mem_nil, or_false]; rintro (rfl | rfl) <;> rfl
          omega
        obtain ⟨x, e, hx⟩ := becomes_of_arrive r7 h
        exact Or.inr (Or.inr ⟨t, x, y, ht, hy, side_white own, hx, e⟩)

theorem next_cases {p : Position} {c : Nat} {q : Clocked} (h : q ∈ Game.moves (⟨p, c⟩ : Clocked)) :
    ∃ mv ∈ p.tries, q = ⟨p.play mv, if p.fresh mv then 0 else c + 1⟩ ∧ (p.play mv).board.inCheck p.turn = false := by
  obtain ⟨_, mv, hm, hr, hc⟩ := Clocked.mem_moves.1 h
  obtain ⟨q, c'⟩ := q
  refine ⟨mv, hm, ?_⟩
  simp only [Position.result] at hr
  split at hr
  · cases hr
  · rename_i legal
    simp only [Option.some.injEq] at hr
    exact ⟨by rw [hr]; exact congrArg _ hc, Bool.eq_false_iff.2 legal⟩

theorem play_over (p : Position) (s u t : Square) (x : Man) : ∃ j, p.play { start := s, goal := u, man := x, over := some t } = ⟨go p.board s u x, p.turn.other, j⟩ := ⟨_, rfl⟩

theorem black_moves {m : Men} {K k X : Square} {c : Nat} {q : Clocked} (h : q ∈ Game.moves (⟨⟨m.board K k X, .black, none⟩, c⟩ : Clocked)) : Black m K k X c q := by
  obtain ⟨mv, hm, rfl, legal⟩ := next_cases h
  obtain ⟨s, x, hs, side, h⟩ := tries_cases hm
  have fr : x.kind = .pawn → ∀ mv : Move, mv.start = s → (⟨m.board K k X, .black, none⟩ : Position).fresh mv = true := by
    obtain ⟨a, b⟩ := x; simp only at side; subst side
    rintro rfl mv rfl; simp only [Position.fresh, hs, decide_true, Bool.true_or]
  have hs' := hs; rw [get_board] at hs'
  rcases man_black hs' side with ⟨rfl, rfl⟩ | ⟨pawn, rfl⟩
  · rcases h with ⟨no, _⟩ | ⟨_, t, ht, rfl, free⟩
    · cases no
    · rw [get_board] at free
      rw [play_plain] at legal ⊢
      have fr : (⟨m.board K s X, .black, none⟩ : Position).fresh { start := s, goal := t, man := ⟨.black, .king⟩ } = decide (m.man K s X t ≠ none) := by
        simp only [Position.fresh, hs, get_board]; simp
      rw [fr]
      have := Black.king (m := m) (K := K) (k := s) (X := X) (c := c) (by unfold Board.attacks at ht; exact ht) free legal
      by_cases h : m.man K s X t = none
      · simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, ite_true] at this ⊢; exact this
      · simp only [h, ne_eq, not_false_eq_true, decide_true, ite_true, ite_false] at this ⊢; exact this
  · rcases h with ⟨_, h⟩ | ⟨no, _⟩
    · rcases pawn_cases h with ⟨t, x, h1, h2, h3, rfl⟩ | ⟨t, u, h1, h2, h3, h4, h5, rfl⟩ | ⟨t, x, y, h1, h2, h3, h4, rfl⟩
      · rw [fr rfl _ rfl]; rw [play_plain] at legal ⊢; rw [get_board] at h2; exact .step pawn h1 h2 h3 legal
      · rw [fr rfl _ rfl]
        obtain ⟨j, e⟩ := play_over ⟨m.board K k X, .black, none⟩ s u t ⟨.black, .pawn⟩
        rw [e] at legal ⊢; rw [get_board] at h3 h5; exact .twice pawn h1 h2 h3 h4 h5 legal
      · rw [fr rfl _ rfl]; rw [play_plain] at legal ⊢; rw [get_board] at h2; exact .takes pawn (by unfold Board.attacks at h1; exact h1) h2 h3 h4 legal
    · exact absurd rfl no

end

/-! ## Taking in passing only adds moves for White -/

theorem tries_sub {b : Board} {c : Side} {j : Option Square} {mv : Move} (h : mv ∈ (⟨b, c, none⟩ : Position).tries) : mv ∈ (⟨b, c, j⟩ : Position).tries := by
  obtain ⟨s, hs, h⟩ := List.mem_flatMap.1 h
  refine List.mem_flatMap.2 ⟨s, hs, ?_⟩
  cases hx : b[s] with
  | none => simp [hx] at h
  | some x =>
    simp only [hx] at h ⊢
    by_cases mine : x.side = c
    · simp only [mine, ne_eq, not_true_eq_false, ite_false] at h ⊢
      by_cases pawn : x.kind = .pawn
      · simp only [pawn, ite_true] at h ⊢
        simp only [pawnMoves, List.mem_append] at h ⊢
        rcases h with h | h
        · exact Or.inl h
        · right
          obtain ⟨t, ht, h⟩ := List.mem_flatMap.1 h
          refine List.mem_flatMap.2 ⟨t, ht, ?_⟩
          cases hy : b[t] with
          | none => simp [hy] at h
          | some y => simp only [hy] at h ⊢; exact h
      · simp only [pawn, ite_false] at h ⊢; exact h
    · simp [mine] at h

theorem wins_jumped {b : Board} {j : Option Square} {c : Nat} : Wins .white (⟨⟨b, .white, none⟩, c⟩ : Clocked) → Wins .white (⟨⟨b, .white, j⟩, c⟩ : Clocked) := by
  rintro ⟨n, h⟩
  refine ⟨n, ?_⟩
  induction n with
  | zero => exact absurd rfl h.1
  | succ n ih =>
    rcases h with h | ⟨_, q, hq, f⟩ | ⟨no, _⟩
    · exact Or.inl (ih h)
    · refine Or.inr (Or.inl ⟨rfl, q, ?_, f⟩)
      obtain ⟨lt, mv, hm, hr, hc⟩ := Clocked.mem_moves.1 hq
      exact Clocked.mem_moves.2 ⟨lt, mv, tries_sub hm, hr, hc⟩
    · exact absurd rfl no

end Solve
