import Proof.Mirror

/-!
# The other color

Turn the board upside down and swap the colors. Every rule of chess stays the same. So whatever is proven about Black is true for White, too: `wins_flip`.

It goes like `Proof/Mirror.lean`; the only difference is that the colors change, too.
-/

def Square.flip (s : Square) : Square := ⟨8 * (7 - s.rank) + s.file, by unfold Square.rank Square.file; omega⟩

theorem Square.flip_flip (s : Square) : s.flip.flip = s := by
  apply Fin.ext; simp only [Square.flip, Square.rank, Square.file]; omega

theorem Square.rank_flip (s : Square) : s.flip.rank = 7 - s.rank := by
  simp only [Square.flip, Square.rank, Square.file]; omega

theorem Square.flip_eq {s t : Square} : s.flip = t ↔ s = t.flip :=
  ⟨fun h => by rw [← h, s.flip_flip], fun h => by rw [h, t.flip_flip]⟩

/-- The other way up and down, the same way sideways. -/
def upended (d : Int × Int) : Int × Int := (d.1, -d.2)

theorem Square.step_flip (s : Square) (d : Int × Int) : s.flip.step (upended d) = (s.step d).map Square.flip := by
  obtain ⟨x, y⟩ := d
  have hf : s.flip.file = s.file := by simp only [Square.flip, Square.rank, Square.file]; omega
  have hr : s.flip.rank = 7 - s.rank := s.rank_flip
  have r8 : s.rank < 8 := by simp only [Square.rank]; omega
  simp only [Square.step, upended, hr, hf]
  by_cases h : 0 ≤ (s.file : Int) + x ∧ (s.file : Int) + x < 8 ∧ 0 ≤ (s.rank : Int) + y ∧ (s.rank : Int) + y < 8
  · have h' : 0 ≤ (s.file : Int) + x ∧ (s.file : Int) + x < 8 ∧ 0 ≤ ((7 - s.rank : Nat) : Int) + -y ∧ ((7 - s.rank : Nat) : Int) + -y < 8 := by omega
    rw [dite_eq_left h, dite_eq_left h']
    simp only [Option.map_some, Option.some.injEq]
    apply Fin.ext; simp only [Square.flip, Square.rank, Square.file] at h h' ⊢; omega
  · have h' : ¬ (0 ≤ (s.file : Int) + x ∧ (s.file : Int) + x < 8 ∧ 0 ≤ ((7 - s.rank : Nat) : Int) + -y ∧ ((7 - s.rank : Nat) : Int) + -y < 8) := by omega
    rw [dite_eq_right h, dite_eq_right h']; rfl

def Man.flip (m : Man) : Man := ⟨m.side.other, m.kind⟩

@[simp] theorem Man.flip_flip (m : Man) : m.flip.flip = m := by obtain ⟨c, k⟩ := m; simp [Man.flip]

def Board.flip (b : Board) : Board := Vector.ofFn fun (s : Square) => b[s.flip].map Man.flip

theorem Board.get_flip (b : Board) (s : Square) : b.flip[s] = b[s.flip].map Man.flip := by simp [Board.flip]

theorem Board.get_flip_flip (b : Board) (s : Square) : b.flip[s.flip] = b[s].map Man.flip := by
  rw [Board.get_flip, b.get_congr s.flip_flip]

theorem Board.flip_flip (b : Board) : b.flip.flip = b :=
  Board.ext_squares fun s => by
    rw [Board.get_flip, Board.get_flip_flip, Option.map_map]
    cases b[s] <;> simp

theorem Board.flip_none {b : Board} {s : Square} : b.flip[s.flip] = none ↔ b[s] = none := by
  rw [Board.get_flip_flip]; simp

theorem Board.flip_set (b : Board) (s : Square) (m : Option Man) : Board.flip (b.set s m) = b.flip.set s.flip (m.map Man.flip) := by
  apply Board.ext_squares; intro t
  rw [Board.get_flip, Board.get_set, Board.get_set, Board.get_flip]
  simp only [Square.flip_eq]
  split <;> rfl

theorem Board.line_flip (b : Board) (d : Int × Int) : ∀ n s, b.flip.line (upended d) n s.flip = (b.line d n s).map Square.flip
  | 0, _ => rfl
  | n + 1, s => by
    simp only [Board.line, Square.step_flip]
    cases s.step d with
    | none => rfl
    | some t =>
      simp only [Option.map_some, Board.flip_none, List.map_cons]
      by_cases h : b[t] = none
      · simp only [h, ite_true, Board.line_flip b d n t]
      · simp only [h, ite_false, List.map_nil]

theorem mem_steps_flip {l l' : List (Int × Int)} (e : ∀ d ∈ l, upended d ∈ l') {s t : Square} (h : t ∈ l.filterMap s.step) : t.flip ∈ l'.filterMap s.flip.step := by
  obtain ⟨d, hd, hs⟩ := List.mem_filterMap.1 h
  exact List.mem_filterMap.2 ⟨upended d, e d hd, by rw [Square.step_flip, hs]; rfl⟩

theorem mem_lines_flip {l : List (Int × Int)} (e : ∀ d ∈ l, upended d ∈ l) {b : Board} {n : Nat} {s t : Square} (h : t ∈ l.flatMap fun d => b.line d n s) :
    t.flip ∈ l.flatMap fun d => b.flip.line d n s.flip := by
  obtain ⟨d, hd, hs⟩ := List.mem_flatMap.1 h
  exact List.mem_flatMap.2 ⟨upended d, e d hd, by rw [Board.line_flip]; exact List.mem_map.2 ⟨t, hs, rfl⟩⟩

theorem Board.attacks_flip {b : Board} {m : Man} {s t : Square} (h : t ∈ b.attacks m s) : t.flip ∈ b.flip.attacks m.flip s.flip := by
  obtain ⟨c, k⟩ := m
  cases k <;> simp only [Board.attacks, Man.flip] at h ⊢
  · exact mem_steps_flip (by cases c <;> decide) h
  · exact mem_steps_flip (by decide) h
  · exact mem_lines_flip (by decide) h
  · exact mem_lines_flip (by decide) h
  · exact mem_lines_flip (by decide) h
  · exact mem_steps_flip (by decide) h

theorem Side.other_inj {a b : Side} : a.other = b.other ↔ a = b := by cases a <;> cases b <;> decide

theorem Board.attacked_flip' {b : Board} {c : Side} {t : Square} (h : b.attacked c t = true) : b.flip.attacked c.other t.flip = true := by
  simp only [Board.attacked, List.any_eq_true] at h ⊢
  obtain ⟨s, _, h⟩ := h
  refine ⟨s.flip, Square.mem_all _, ?_⟩
  rw [Board.get_flip_flip]
  split at h
  · cases h
  · rename_i m hm
    rw [hm]
    simp only [Option.map_some, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h ⊢
    exact ⟨congrArg Side.other h.1, Board.attacks_flip h.2⟩

theorem Board.attacked_flip (b : Board) (c : Side) (t : Square) : b.flip.attacked c.other t.flip = b.attacked c t := by
  apply Bool.eq_iff_iff.2
  refine ⟨fun h => ?_, Board.attacked_flip'⟩
  have := Board.attacked_flip' h
  rwa [Board.flip_flip, Square.flip_flip, Side.other_other] at this

theorem Board.inCheck_flip' {b : Board} {c : Side} (h : b.inCheck c = true) : b.flip.inCheck c.other = true := by
  simp only [Board.inCheck, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨s, _, h, a⟩ := h
  exact ⟨s.flip, Square.mem_all _, by rw [Board.get_flip_flip, h]; rfl, by rw [Board.attacked_flip]; exact a⟩

theorem Board.inCheck_flip (b : Board) (c : Side) : b.flip.inCheck c.other = b.inCheck c := by
  apply Bool.eq_iff_iff.2
  refine ⟨fun h => ?_, Board.inCheck_flip'⟩
  have := Board.inCheck_flip' h
  rwa [Board.flip_flip, Side.other_other] at this

/-! ## Moves -/

attribute [local irreducible] Board.flip Square.flip Board.attacks Board.attacked Board.inCheck Square.all Square.step

def Move.flip (m : Move) : Move :=
  { start := m.start.flip, goal := m.goal.flip, man := m.man.flip, passed := m.passed.map Square.flip, over := m.over.map Square.flip }

namespace Position

def flip (p : Position) : Position := { board := p.board.flip, turn := p.turn.other, jumped := p.jumped.map Square.flip }

theorem flip_flip (p : Position) : p.flip.flip = p := by
  obtain ⟨b, t, j⟩ := p
  simp only [flip, Board.flip_flip, Option.map_map, Side.other_other]
  cases j <;> simp [Square.flip_flip]

theorem mem_arrive_flip {p : Position} {s t : Square} {m : Move} (h : m ∈ p.arrive s t) : m.flip ∈ p.flip.arrive s.flip t.flip := by
  have r8 : t.rank < 8 := by simp only [Square.rank]; omega
  simp only [arrive, Square.rank_flip] at h ⊢
  split at h <;> rename_i e
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h
    rw [ite_eq_left (by omega)]; exact List.mem_map.2 ⟨k, hk, rfl⟩
  · rw [ite_eq_right (by omega)]
    rw [List.mem_singleton] at *
    subst h; rfl

theorem ahead_flip (s : Square) (c : Side) : s.flip.step (0, c.other.forward) = (s.step (0, c.forward)).map Square.flip := by
  have := s.step_flip (0, c.forward)
  rw [← this]; cases c <;> rfl
theorem twice_flip (s : Square) (c : Side) : s.flip.step (0, 2 * c.other.forward) = (s.step (0, 2 * c.forward)).map Square.flip := by
  have := s.step_flip (0, 2 * c.forward)
  rw [← this]; cases c <;> rfl
theorem back_flip (s : Square) (c : Side) : s.flip.step (0, -c.other.forward) = (s.step (0, -c.forward)).map Square.flip := by
  have := s.step_flip (0, -c.forward)
  rw [← this]; cases c <;> rfl

theorem board_flip (p : Position) (s : Square) : p.flip.board[s.flip] = p.board[s].map Man.flip := Board.get_flip_flip _ _

theorem home_flip (s : Square) (c : Side) : s.flip.rank = c.other.home ↔ s.rank = c.home := by
  have r8 : s.rank < 8 := by simp only [Square.rank]; omega
  rw [Square.rank_flip]; cases c <;> simp only [Side.home, Side.other] <;> omega

theorem mem_pawnMoves_flip {p : Position} {s : Square} {m : Move} (h : m ∈ p.pawnMoves s) : m.flip ∈ p.flip.pawnMoves s.flip := by
  simp only [pawnMoves, List.mem_append] at h ⊢
  rw [show p.flip.turn = p.turn.other from rfl]
  rcases h with h | h
  · left
    rw [ahead_flip]
    cases ht : s.step (0, p.turn.forward) with
    | none => simp [ht] at h
    | some t =>
      simp only [ht, Option.map_some, board_flip, Option.map_eq_none_iff] at h ⊢
      by_cases free : p.board[t] = none
      · simp only [free, ite_true, List.mem_append, home_flip] at h ⊢
        rcases h with h | h
        · exact Or.inl (mem_arrive_flip h)
        · right
          by_cases home : s.rank = p.turn.home
          · simp only [home, ite_true, twice_flip] at h ⊢
            cases hu : s.step (0, 2 * p.turn.forward) with
            | none => simp [hu] at h
            | some u =>
              simp only [hu, Option.map_some, board_flip, Option.map_eq_none_iff] at h ⊢
              by_cases free : p.board[u] = none
              · simp only [free, ite_true, List.mem_singleton] at h ⊢; subst h; rfl
              · simp only [free, ite_false] at h; cases h
          · simp only [home, ite_false] at h; cases h
      · simp only [free, ite_false] at h; cases h
  · right
    obtain ⟨t, ht, h⟩ := List.mem_flatMap.1 h
    refine List.mem_flatMap.2 ⟨t.flip, Board.attacks_flip ht, ?_⟩
    simp only [board_flip]
    cases hx : p.board[t] with
    | some x =>
      simp only [hx, Option.map_some, show x.flip.side = x.side.other from rfl, Side.other_inj] at h ⊢
      by_cases mine : x.side = p.turn
      · simp [mine] at h
      · simp only [mine, ite_false] at h ⊢; exact mem_arrive_flip h
    | none =>
      simp only [hx, Option.map_none] at h ⊢
      by_cases j : p.jumped = some t
      · have : p.flip.jumped = some t.flip := by simp [flip, j]
        simp only [this, j, ite_true, List.mem_singleton] at h ⊢
        subst h; simp only [Move.flip, back_flip, Option.map_none, Man.flip]
      · simp [j] at h

theorem mem_tries_flip {p : Position} {m : Move} (h : m ∈ p.tries) : m.flip ∈ p.flip.tries := by
  obtain ⟨s, _, h⟩ := List.mem_flatMap.1 h
  refine List.mem_flatMap.2 ⟨s.flip, Square.mem_all _, ?_⟩
  simp only [board_flip]
  rw [show p.flip.turn = p.turn.other from rfl]
  cases hx : p.board[s] with
  | none => simp [hx] at h
  | some x =>
    simp only [hx, Option.map_some, show x.flip.side = x.side.other from rfl, show x.flip.kind = x.kind from rfl, ne_eq, Side.other_inj] at h ⊢
    by_cases mine : x.side = p.turn
    · simp only [mine, not_true_eq_false, ite_false] at h ⊢
      by_cases pawn : x.kind = .pawn
      · simp only [pawn, ite_true] at h ⊢; exact mem_pawnMoves_flip h
      · simp only [pawn, ite_false] at h ⊢
        obtain ⟨t, ht, h⟩ := List.mem_filterMap.1 h
        refine List.mem_filterMap.2 ⟨t.flip, Board.attacks_flip ht, ?_⟩
        rw [board_flip]
        cases hy : p.board[t] with
        | none => simp only [hy, Option.map_none] at h ⊢; cases h; rfl
        | some y =>
          simp only [hy, Option.map_some, show y.flip.side = y.side.other from rfl, Side.other_inj] at h ⊢
          by_cases own : y.side = p.turn
          · simp [own] at h
          · simp only [own, ite_false] at h ⊢; cases h; rfl
    · simp [mine] at h

theorem play_flip (p : Position) (m : Move) : p.flip.play m.flip = (p.play m).flip := by
  have board : (p.flip.play m.flip).board = (p.play m).board.flip := by
    simp only [play, flip, Move.flip, Board.flip_set]
    cases m.passed <;> simp only [Option.map_none, Option.map_some, Board.flip_set]
  have jumped : (p.flip.play m.flip).jumped = (p.play m).jumped.map Square.flip := by
    have key : ∀ t : Square, (Square.all.any fun s => (p.flip.play m.flip).board[s] = some ⟨p.turn.other.other, .pawn⟩ && ((p.flip.play m.flip).board.attacks ⟨p.turn.other.other, .pawn⟩ s).contains t.flip)
        = (Square.all.any fun s => (p.play m).board[s] = some ⟨p.turn.other, .pawn⟩ && ((p.play m).board.attacks ⟨p.turn.other, .pawn⟩ s).contains t) := by
      intro t
      rw [board]
      generalize (p.play m).board = b
      apply Bool.eq_iff_iff.2
      simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem]
      constructor
      · rintro ⟨s, _, h, a⟩
        refine ⟨s.flip, Square.mem_all _, ?_, ?_⟩
        · rw [Board.get_flip] at h
          cases hx : b[s.flip] with
          | none => rw [hx] at h; cases h
          | some x =>
            rw [hx] at h; simp only [Option.map_some, Option.some.injEq] at h
            rw [← x.flip_flip, h]; simp [Man.flip]
        · have := Board.attacks_flip a
          rw [Board.flip_flip, Square.flip_flip] at this
          simpa [Man.flip] using this
      · rintro ⟨s, _, h, a⟩
        exact ⟨s.flip, Square.mem_all _, by rw [Board.get_flip_flip, h]; rfl, Board.attacks_flip a⟩
    show Option.filter _ m.flip.over = (Option.filter _ m.over).map Square.flip
    cases ho : m.over with
    | none => simp [Move.flip, ho]
    | some t =>
      have k := key t
      simp only [Move.flip, ho, Option.map_some, Option.filter_some]
      simp only [show p.flip.turn = p.turn.other from rfl]
      refine Eq.trans (b := if (Square.all.any fun s => (p.flip.play m.flip).board[s] = some ⟨p.turn.other.other, .pawn⟩ && ((p.flip.play m.flip).board.attacks ⟨p.turn.other.other, .pawn⟩ s).contains t.flip) = true then some t.flip else none) rfl ?_
      rw [k]
      refine Eq.trans (b := (if (Square.all.any fun s => (p.play m).board[s] = some ⟨p.turn.other, .pawn⟩ && ((p.play m).board.attacks ⟨p.turn.other, .pawn⟩ s).contains t) = true then some t else none).map Square.flip) ?_ rfl
      split <;> rfl
  have turn : (p.flip.play m.flip).turn = (p.play m).turn.other := rfl
  show (⟨_, _, _⟩ : Position) = ⟨_, _, _⟩
  exact Position.mk.injEq .. |>.mpr ⟨board, turn, jumped⟩

theorem mem_moves_flip' {p q : Position} (h : q ∈ p.moves) : q.flip ∈ p.flip.moves := by
  obtain ⟨m, hm, h⟩ := List.mem_filterMap.1 h
  refine List.mem_filterMap.2 ⟨m.flip, mem_tries_flip hm, ?_⟩
  simp only [result] at h ⊢
  rw [play_flip]
  have e : (p.play m).flip.board.inCheck p.flip.turn = (p.play m).board.inCheck p.turn := Board.inCheck_flip _ _
  rw [e]
  split at h
  · cases h
  · rename_i ok; cases h; simp only [ok]; rfl

theorem mem_moves_flip {p q : Position} (h : q ∈ p.flip.moves) : q.flip ∈ p.moves := by
  have := mem_moves_flip' h; rwa [flip_flip] at this

theorem moves_flip_nil {p : Position} (h : p.moves = []) : p.flip.moves = [] := by
  apply List.eq_nil_iff_forall_not_mem.2; intro q hq
  have := mem_moves_flip hq; rw [h] at this; cases this

end Position

/-- What a side can force in a position, the other one can force with the colors swapped. -/
theorem Forces.flip {c : Side} : ∀ {n : Nat} {p : Position}, Forces c n p → Forces c.other n p.flip
  | 0, p, ⟨t, stuck, chk⟩ => ⟨fun e => t (Side.other_inj.1 e), Position.moves_flip_nil stuck, (Board.inCheck_flip p.board p.turn).trans chk⟩
  | n + 1, p, Or.inl h => Or.inl h.flip
  | n + 1, p, Or.inr (Or.inl ⟨t, q, hq, f⟩) => Or.inr (Or.inl ⟨congrArg Side.other t, q.flip, Position.mem_moves_flip' hq, f.flip⟩)
  | n + 1, p, Or.inr (Or.inr ⟨t, ne, all⟩) => Or.inr (Or.inr ⟨fun e => t (Side.other_inj.1 e),
      fun e => ne (by have := Position.moves_flip_nil (p := p.flip) e; rwa [Position.flip_flip] at this),
      fun q hq => by have := (all q.flip (Position.mem_moves_flip hq)).flip; rwa [Position.flip_flip] at this⟩)

/-- **Theorem 15.** Black wins if White wins with the colors swapped, and the other way round. -/
theorem wins_flip {c : Side} {p : Position} : Wins c.other p.flip ↔ Wins c p :=
  ⟨fun ⟨n, h⟩ => ⟨n, by have := h.flip; rwa [Position.flip_flip, Side.other_other] at this⟩, fun ⟨n, h⟩ => ⟨n, h.flip⟩⟩
