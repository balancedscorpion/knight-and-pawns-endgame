import Proof.Rules

/-!
# Mirror images

Swap the a-file and the h-file, the b-file and the g-file, and so on. Every rule of chess stays the same
(castling, which isn't in these rules, would be the exception). So a position and its mirror image have the same verdict:
`Forces.mirror`, `wins_mirror`, `drawn_mirror`.
-/

def Square.mirror (s : Square) : Square := ⟨8 * s.rank + (7 - s.file), by unfold Square.rank Square.file; omega⟩

theorem Square.mirror_mirror (s : Square) : s.mirror.mirror = s := by
  apply Fin.ext; simp only [Square.mirror, Square.rank, Square.file]; omega

@[simp] theorem Square.rank_mirror (s : Square) : s.mirror.rank = s.rank := by
  simp only [Square.mirror, Square.rank, Square.file]; omega

theorem Square.mirror_eq {s t : Square} : s.mirror = t ↔ s = t.mirror :=
  ⟨fun h => by rw [← h, s.mirror_mirror], fun h => by rw [h, t.mirror_mirror]⟩

theorem Square.mirror_inj {s t : Square} : s.mirror = t.mirror ↔ s = t := by
  rw [Square.mirror_eq, Square.mirror_mirror]

theorem Square.mem_all (s : Square) : s ∈ Square.all := List.mem_finRange s

/-- The other way sideways, the same way up and down. -/
def turned (d : Int × Int) : Int × Int := (-d.1, d.2)

theorem Square.step_mirror (s : Square) (d : Int × Int) : s.mirror.step (turned d) = (s.step d).map Square.mirror := by
  obtain ⟨x, y⟩ := d
  have hf : s.file < 8 := Nat.mod_lt _ (by decide)
  have hr : s.mirror.rank = s.rank := s.rank_mirror
  have hm : s.mirror.file = 7 - s.file := by simp only [Square.mirror, Square.rank, Square.file]; omega
  simp only [Square.step, turned, hr, hm]
  by_cases h : 0 ≤ (s.file : Int) + x ∧ (s.file : Int) + x < 8 ∧ 0 ≤ (s.rank : Int) + y ∧ (s.rank : Int) + y < 8
  · have h' : 0 ≤ ((7 - s.file : Nat) : Int) + -x ∧ ((7 - s.file : Nat) : Int) + -x < 8 ∧ 0 ≤ (s.rank : Int) + y ∧ (s.rank : Int) + y < 8 := by omega
    rw [dite_eq_left h, dite_eq_left h']
    simp only [Option.map_some, Option.some.injEq]
    apply Fin.ext; simp only [Square.mirror, Square.rank, Square.file] at h h' ⊢; omega
  · have h' : ¬ (0 ≤ ((7 - s.file : Nat) : Int) + -x ∧ ((7 - s.file : Nat) : Int) + -x < 8 ∧ 0 ≤ (s.rank : Int) + y ∧ (s.rank : Int) + y < 8) := by omega
    rw [dite_eq_right h, dite_eq_right h']; rfl

def Board.mirror (b : Board) : Board := Vector.ofFn fun (s : Square) => b[s.mirror]

@[simp] theorem Board.get_mirror (b : Board) (s : Square) : b.mirror[s] = b[s.mirror] := by
  simp [Board.mirror]

theorem Board.ext_squares {a b : Board} (h : ∀ s : Square, a[s] = b[s]) : a = b := by
  apply Vector.ext; intro i hi; exact h ⟨i, hi⟩

theorem Board.get_congr (b : Board) {s t : Square} (h : s = t) : b[s] = b[t] := by rw [h]

theorem Board.get_mirror_mirror (b : Board) (s : Square) : b.mirror[s.mirror] = b[s] := by
  rw [Board.get_mirror]; exact b.get_congr s.mirror_mirror

theorem Board.mirror_mirror (b : Board) : b.mirror.mirror = b :=
  Board.ext_squares fun s => by rw [Board.get_mirror]; exact b.get_mirror_mirror s

/-- The board with `m` on the square `s` (or nothing there). -/
theorem Board.get_set (b : Board) (s t : Square) (m : Option Man) : (b.set s m)[t] = if s = t then m else b[t] := by
  simp only [Fin.getElem_fin, Vector.getElem_set, Fin.ext_iff]

theorem Board.mirror_set (b : Board) (s : Square) (m : Option Man) : Board.mirror (b.set s m) = b.mirror.set s.mirror m := by
  apply Board.ext_squares; intro t
  rw [Board.get_mirror, Board.get_set, Board.get_set, Board.get_mirror]
  simp only [Square.mirror_eq]

theorem Board.line_mirror (b : Board) (d : Int × Int) : ∀ n s, b.mirror.line (turned d) n s.mirror = (b.line d n s).map Square.mirror
  | 0, _ => rfl
  | n + 1, s => by
    simp only [Board.line, Square.step_mirror]
    cases s.step d with
    | none => rfl
    | some t =>
      simp only [Option.map_some, Board.get_mirror_mirror, List.map_cons]
      by_cases h : b[t] = none
      · simp only [h, ite_true, Board.line_mirror b d n t]
      · simp only [h, ite_false, List.map_nil]

/-- A list of directions that has with every direction the turned one, too. -/
def Even (l : List (Int × Int)) : Prop := ∀ d ∈ l, turned d ∈ l

theorem mem_steps_mirror {l : List (Int × Int)} (e : Even l) {s t : Square} (h : t ∈ l.filterMap s.step) : t.mirror ∈ l.filterMap s.mirror.step := by
  obtain ⟨d, hd, hs⟩ := List.mem_filterMap.1 h
  exact List.mem_filterMap.2 ⟨turned d, e d hd, by rw [Square.step_mirror, hs]; rfl⟩

theorem mem_lines_mirror {l : List (Int × Int)} (e : Even l) {b : Board} {n : Nat} {s t : Square} (h : t ∈ l.flatMap fun d => b.line d n s) :
    t.mirror ∈ l.flatMap fun d => b.mirror.line d n s.mirror := by
  obtain ⟨d, hd, hs⟩ := List.mem_flatMap.1 h
  exact List.mem_flatMap.2 ⟨turned d, e d hd, by rw [Board.line_mirror]; exact List.mem_map.2 ⟨t, hs, rfl⟩⟩

theorem Board.attacks_mirror {b : Board} {m : Man} {s t : Square} (h : t ∈ b.attacks m s) : t.mirror ∈ b.mirror.attacks m s.mirror := by
  obtain ⟨c, k⟩ := m
  cases k <;> simp only [Board.attacks] at h ⊢
  · exact mem_steps_mirror (by cases c <;> unfold Even <;> decide) h
  · exact mem_steps_mirror (by unfold Even; decide) h
  · exact mem_lines_mirror (by unfold Even; decide) h
  · exact mem_lines_mirror (by unfold Even; decide) h
  · exact mem_lines_mirror (by unfold Even; decide) h
  · exact mem_steps_mirror (by unfold Even; decide) h

theorem Board.attacked_mirror' {b : Board} {c : Side} {t : Square} (h : b.attacked c t = true) : b.mirror.attacked c t.mirror = true := by
  simp only [Board.attacked, List.any_eq_true] at h ⊢
  obtain ⟨s, _, h⟩ := h
  refine ⟨s.mirror, Square.mem_all _, ?_⟩
  rw [Board.get_mirror_mirror]
  split at h
  · cases h
  · rename_i m hm
    rw [hm]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h ⊢
    exact ⟨h.1, Board.attacks_mirror h.2⟩

theorem Board.attacked_mirror (b : Board) (c : Side) (t : Square) : b.mirror.attacked c t.mirror = b.attacked c t := by
  apply Bool.eq_iff_iff.2
  refine ⟨fun h => ?_, Board.attacked_mirror'⟩
  have := Board.attacked_mirror' h
  rwa [Board.mirror_mirror, Square.mirror_mirror] at this

theorem Board.inCheck_mirror' {b : Board} {c : Side} (h : b.inCheck c = true) : b.mirror.inCheck c = true := by
  simp only [Board.inCheck, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨s, _, h, a⟩ := h
  exact ⟨s.mirror, Square.mem_all _, by rw [Board.get_mirror_mirror]; exact h, by rw [Board.attacked_mirror]; exact a⟩

theorem Board.inCheck_mirror (b : Board) (c : Side) : b.mirror.inCheck c = b.inCheck c := by
  apply Bool.eq_iff_iff.2
  refine ⟨fun h => ?_, Board.inCheck_mirror'⟩
  have := Board.inCheck_mirror' h
  rwa [Board.mirror_mirror] at this

/-! ## Moves -/

attribute [local irreducible] Board.mirror Square.mirror Board.attacks Board.attacked Board.inCheck Square.all Square.step

def Move.mirror (m : Move) : Move :=
  { start := m.start.mirror, goal := m.goal.mirror, man := m.man, passed := m.passed.map Square.mirror, over := m.over.map Square.mirror }

namespace Position

def mirror (p : Position) : Position := { board := p.board.mirror, turn := p.turn, jumped := p.jumped.map Square.mirror }

theorem mirror_mirror (p : Position) : p.mirror.mirror = p := by
  obtain ⟨b, t, j⟩ := p
  simp only [mirror, Board.mirror_mirror, Option.map_map]
  cases j <;> simp [Square.mirror_mirror]

theorem mem_arrive {p : Position} {s t : Square} {m : Move} (h : m ∈ p.arrive s t) : m.mirror ∈ p.mirror.arrive s.mirror t.mirror := by
  simp only [arrive, Square.rank_mirror] at h ⊢
  split at h <;> rename_i e
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h
    rw [ite_eq_left e]; exact List.mem_map.2 ⟨k, hk, rfl⟩
  · rw [ite_eq_right e, List.mem_singleton] at *
    subst h; rfl

theorem step_ahead (s : Square) (y : Int) : s.mirror.step (0, y) = (s.step (0, y)).map Square.mirror := by
  have := s.step_mirror (0, y); simpa [turned] using this

theorem board_mirror (p : Position) (s : Square) : p.mirror.board[s.mirror] = p.board[s] := Board.get_mirror_mirror _ _

theorem mem_pawnMoves {p : Position} {s : Square} {m : Move} (h : m ∈ p.pawnMoves s) : m.mirror ∈ p.mirror.pawnMoves s.mirror := by
  simp only [pawnMoves, List.mem_append] at h ⊢
  rw [show p.mirror.turn = p.turn from rfl]
  rcases h with h | h
  · left
    rw [step_ahead]
    cases ht : s.step (0, p.turn.forward) with
    | none => simp [ht] at h
    | some t =>
      simp only [ht, Option.map_some, board_mirror] at h ⊢
      by_cases free : p.board[t] = none
      · simp only [free, ite_true, List.mem_append, Square.rank_mirror] at h ⊢
        rcases h with h | h
        · exact Or.inl (mem_arrive h)
        · right
          by_cases home : s.rank = p.turn.home
          · simp only [home, ite_true, step_ahead] at h ⊢
            cases hu : s.step (0, 2 * p.turn.forward) with
            | none => simp [hu] at h
            | some u =>
              simp only [hu, Option.map_some, board_mirror] at h ⊢
              by_cases free : p.board[u] = none
              · simp only [free, ite_true, List.mem_singleton] at h ⊢; subst h; rfl
              · simp only [free, ite_false] at h; cases h
          · simp only [home, ite_false] at h; cases h
      · simp only [free, ite_false] at h; cases h
  · right
    obtain ⟨t, ht, h⟩ := List.mem_flatMap.1 h
    refine List.mem_flatMap.2 ⟨t.mirror, Board.attacks_mirror ht, ?_⟩
    simp only [board_mirror]
    cases hx : p.board[t] with
    | some x =>
      simp only [hx] at h ⊢
      by_cases mine : x.side = p.turn
      · simp [mine] at h
      · simp only [mine, ite_false] at h ⊢; exact mem_arrive h
    | none =>
      simp only [hx] at h ⊢
      by_cases j : p.jumped = some t
      · have : p.mirror.jumped = some t.mirror := by simp [mirror, j]
        simp only [this, j, ite_true, List.mem_singleton] at h ⊢
        subst h; simp only [Move.mirror, step_ahead, Option.map_none]
      · simp [j] at h

theorem mem_tries {p : Position} {m : Move} (h : m ∈ p.tries) : m.mirror ∈ p.mirror.tries := by
  obtain ⟨s, _, h⟩ := List.mem_flatMap.1 h
  refine List.mem_flatMap.2 ⟨s.mirror, Square.mem_all _, ?_⟩
  simp only [board_mirror]
  rw [show p.mirror.turn = p.turn from rfl]
  cases hx : p.board[s] with
  | none => simp [hx] at h
  | some x =>
    simp only [hx] at h ⊢
    by_cases mine : x.side = p.turn
    · simp only [mine, ne_eq, not_true_eq_false, ite_false] at h ⊢
      by_cases pawn : x.kind = .pawn
      · simp only [pawn, ite_true] at h ⊢; exact mem_pawnMoves h
      · simp only [pawn, ite_false] at h ⊢
        obtain ⟨t, ht, h⟩ := List.mem_filterMap.1 h
        refine List.mem_filterMap.2 ⟨t.mirror, Board.attacks_mirror ht, ?_⟩
        rw [board_mirror]
        cases hy : p.board[t] with
        | none => simp only [hy] at h ⊢; cases h; rfl
        | some y =>
          simp only [hy] at h ⊢
          by_cases own : y.side = p.turn
          · simp [own] at h
          · simp only [own, ite_false] at h ⊢; cases h; rfl
    · simp [mine] at h

theorem play_mirror (p : Position) (m : Move) : p.mirror.play m.mirror = (p.play m).mirror := by
  have board : (p.mirror.play m.mirror).board = (p.play m).board.mirror := by
    simp only [play, mirror, Move.mirror, Board.mirror_set]
    cases m.passed <;> simp only [Option.map_none, Option.map_some, Board.mirror_set]
  have jumped : (p.mirror.play m.mirror).jumped = (p.play m).jumped.map Square.mirror := by
    have key : ∀ t : Square, (Square.all.any fun s => (p.mirror.play m.mirror).board[s] = some ⟨p.turn.other, .pawn⟩ && ((p.mirror.play m.mirror).board.attacks ⟨p.turn.other, .pawn⟩ s).contains t.mirror)
        = (Square.all.any fun s => (p.play m).board[s] = some ⟨p.turn.other, .pawn⟩ && ((p.play m).board.attacks ⟨p.turn.other, .pawn⟩ s).contains t) := by
      intro t
      rw [board]
      generalize (p.play m).board = b
      apply Bool.eq_iff_iff.2
      simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem]
      constructor
      · rintro ⟨s, _, h, a⟩
        refine ⟨s.mirror, Square.mem_all _, by rw [← Board.get_mirror]; exact h, ?_⟩
        have := Board.attacks_mirror a
        rwa [Board.mirror_mirror, Square.mirror_mirror] at this
      · rintro ⟨s, _, h, a⟩
        exact ⟨s.mirror, Square.mem_all _, by rw [Board.get_mirror_mirror]; exact h, Board.attacks_mirror a⟩
    show Option.filter _ m.mirror.over = (Option.filter _ m.over).map Square.mirror
    cases ho : m.over with
    | none => simp [Move.mirror, ho]
    | some t =>
      have k := key t
      simp only [Move.mirror, ho, Option.map_some, Option.filter_some]
      simp only [show p.mirror.turn = p.turn from rfl]
      refine Eq.trans (b := if (Square.all.any fun s => (p.mirror.play m.mirror).board[s] = some ⟨p.turn.other, .pawn⟩ && ((p.mirror.play m.mirror).board.attacks ⟨p.turn.other, .pawn⟩ s).contains t.mirror) = true then some t.mirror else none) rfl ?_
      rw [k]
      refine Eq.trans (b := (if (Square.all.any fun s => (p.play m).board[s] = some ⟨p.turn.other, .pawn⟩ && ((p.play m).board.attacks ⟨p.turn.other, .pawn⟩ s).contains t) = true then some t else none).map Square.mirror) ?_ rfl
      split <;> rfl
  have turn : (p.mirror.play m.mirror).turn = (p.play m).turn := rfl
  show (⟨_, _, _⟩ : Position) = ⟨_, _, _⟩
  exact Position.mk.injEq .. |>.mpr ⟨board, turn, jumped⟩

theorem mem_moves {p q : Position} (h : q ∈ p.moves) : q.mirror ∈ p.mirror.moves := by
  obtain ⟨m, hm, h⟩ := List.mem_filterMap.1 h
  refine List.mem_filterMap.2 ⟨m.mirror, mem_tries hm, ?_⟩
  simp only [result] at h ⊢
  rw [play_mirror]
  have e : (p.play m).mirror.board.inCheck p.mirror.turn = (p.play m).board.inCheck p.turn := Board.inCheck_mirror _ _
  rw [e]
  split at h
  · cases h
  · rename_i ok; cases h; simp only [ok]; rfl

theorem mem_moves_mirror {p q : Position} (h : q ∈ p.mirror.moves) : q.mirror ∈ p.moves := by
  have := mem_moves h; rwa [mirror_mirror] at this

theorem moves_mirror_nil {p : Position} (h : p.moves = []) : p.mirror.moves = [] := by
  apply List.eq_nil_iff_forall_not_mem.2; intro q hq
  have := mem_moves_mirror hq; rw [h] at this; cases this

end Position

/-- **Theorem 7.** What a side can force in a position, it can force in the mirror image as well. -/
theorem Forces.mirror {c : Side} : ∀ {n : Nat} {p : Position}, Forces c n p → Forces c n p.mirror
  | 0, p, ⟨t, stuck, chk⟩ => ⟨t, Position.moves_mirror_nil stuck, (Board.inCheck_mirror p.board p.turn).trans chk⟩
  | n + 1, p, Or.inl h => Or.inl h.mirror
  | n + 1, p, Or.inr (Or.inl ⟨t, q, hq, f⟩) => Or.inr (Or.inl ⟨t, q.mirror, Position.mem_moves hq, f.mirror⟩)
  | n + 1, p, Or.inr (Or.inr ⟨t, ne, all⟩) => Or.inr (Or.inr ⟨t,
      fun e => ne (by have := Position.moves_mirror_nil (p := p.mirror) e; rwa [Position.mirror_mirror] at this),
      fun q hq => by have := (all q.mirror (Position.mem_moves_mirror hq)).mirror; rwa [Position.mirror_mirror] at this⟩)

theorem Forces.of_mirror {c : Side} {n : Nat} {p : Position} (h : Forces c n p.mirror) : Forces c n p := by
  have := h.mirror; rwa [Position.mirror_mirror] at this

theorem wins_mirror {c : Side} {p : Position} : Wins c p.mirror ↔ Wins c p :=
  ⟨fun ⟨n, h⟩ => ⟨n, h.of_mirror⟩, fun ⟨n, h⟩ => ⟨n, h.mirror⟩⟩

theorem drawn_mirror {p : Position} : Drawn p.mirror ↔ Drawn p := by
  simp only [Drawn, wins_mirror]
