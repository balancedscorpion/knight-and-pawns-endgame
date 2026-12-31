import Further.Lists
import Proof.Any

/-!
# A bare king

`bare_never_wins`: a side that has nothing left but its king never wins.
-/

open Solve

/-- `c` has nothing but his king. -/
def Board.bare (b : Board) (c : Side) : Bool := Square.all.all fun s => match b[s] with
  | none => true
  | some m => decide (m.side ≠ c) || decide (m.kind = .king)

theorem Board.bare_iff {b : Board} {c : Side} : b.bare c = true ↔ ∀ s : Square, ∀ m, b[s] = some m → m.side = c → m.kind = .king := by
  simp only [Board.bare, List.all_eq_true]
  constructor
  · intro h s m e hm
    have := h s (List.mem_finRange s)
    rw [e] at this; simpa [hm] using this
  · intro h s _
    split
    · rfl
    · rename_i m e
      by_cases hm : m.side = c
      · simp [h s m e hm]
      · simp [hm]

theorem mem_arrive_man {p : Position} {s t : Square} {m : Move} (h : m ∈ p.arrive s t) : m.man.side = p.turn := by
  unfold Position.arrive at h
  split at h
  · obtain ⟨_, _, rfl⟩ := List.mem_map.1 h; rfl
  · rw [List.mem_singleton.1 h]

/-- Who moves: one of the men of the side to move, and what stands on the goal afterwards belongs to that side, too. If it isn't a pawn, it's the same man. -/
theorem mem_tries_man {p : Position} {m : Move} (h : m ∈ p.tries) :
    m.man.side = p.turn ∧ ∃ x, p.board[m.start] = some x ∧ x.side = p.turn ∧ (x.kind ≠ .pawn → m.man = x) := by
  unfold Position.tries at h
  obtain ⟨s, _, h⟩ := List.mem_flatMap.1 h
  split at h
  · cases h
  rename_i x hx
  split at h
  · cases h
  rename_i side
  have side : x.side = p.turn := Classical.not_not.1 side
  split at h
  · rename_i pawn
    have : m.man.side = p.turn ∧ m.start = s := by
      unfold Position.pawnMoves at h
      have arr : ∀ {t}, m ∈ p.arrive s t → m.man.side = p.turn ∧ m.start = s := fun {t} h => ⟨mem_arrive_man h, by
        unfold Position.arrive at h
        split at h
        · obtain ⟨_, _, rfl⟩ := List.mem_map.1 h; rfl
        · rw [List.mem_singleton.1 h]⟩
      dsimp only at h
      rcases List.mem_append.1 h with h | h
      · split at h
        · cases h
        · split at h
          · rcases List.mem_append.1 h with h | h
            · exact arr h
            · split at h
              · split at h
                · cases h
                · split at h
                  · rw [List.mem_singleton.1 h]; exact ⟨rfl, rfl⟩
                  · cases h
              · cases h
          · cases h
      · obtain ⟨t, _, h⟩ := List.mem_flatMap.1 h
        split at h
        · split at h
          · cases h
          · exact arr h
        · split at h
          · rw [List.mem_singleton.1 h]; exact ⟨rfl, rfl⟩
          · cases h
    obtain ⟨ms, e⟩ := this; subst e
    exact ⟨ms, x, hx, side, fun no => absurd pawn no⟩
  · obtain ⟨t, _, h⟩ := List.mem_filterMap.1 h
    split at h
    · cases h; exact ⟨side, x, hx, side, fun _ => rfl⟩
    · split at h
      · cases h
      · cases h; exact ⟨side, x, hx, side, fun _ => rfl⟩

theorem get_setS (b : Board) (s t : Square) (x : Option Man) : (b.set s x)[t] = if s = t then x else b[t] := by
  rw [Fin.getElem_fin, Vector.getElem_set]; simp only [Fin.ext_iff]; rfl

theorem bare_play {p : Position} {m : Move} {c : Side} (h : p.board.bare c = true) (hm : m ∈ p.tries) : (p.play m).board.bare c = true := by
  rw [Board.bare_iff] at h ⊢
  obtain ⟨side, x, hx, xs, same⟩ := mem_tries_man hm
  intro s y e hy
  have base : ∀ b : Board, (∀ (t : Square) z, b[t] = some z → p.board[t] = some z) → (b.set m.goal (some m.man))[s] = some y → y.kind = .king := by
    intro b hb e
    rw [get_setS] at e
    split at e
    · have e : m.man = y := Option.some.inj e
      have king := h m.start x hx (by rw [xs, ← side, e, hy])
      rw [← e, same (by rw [king]; decide), king]
    · exact h s y (hb s y e) hy
  have one : ∀ (t : Square) z, (p.board.set m.start none)[t] = some z → p.board[t] = some z := by
    intro t z e; rw [get_setS] at e; split at e
    · cases e
    · exact e
  cases hp : m.passed with
  | none => simp only [Position.play, hp] at e; exact base _ one e
  | some u =>
    simp only [Position.play, hp] at e
    refine base _ (fun t z e => ?_) e
    rw [get_setS] at e; split at e
    · cases e
    · exact one t z e

theorem around_back : ∀ d ∈ around, (-d.1, -d.2) ∈ around := by decide

/-- A bare king gives check only where he could be taken himself. -/
theorem bare_check {b : Board} {c : Side} (h : b.bare c = true) (check : b.inCheck c.other = true) : b.inCheck c = true := by
  rw [Board.bare_iff] at h
  simp only [Board.inCheck, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Side.other_other] at check ⊢
  obtain ⟨s, _, hs, att⟩ := check
  simp only [Board.attacked, List.any_eq_true] at att
  obtain ⟨t, _, att⟩ := att
  split at att
  · cases att
  rename_i m hm
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at att
  have king := h t m hm att.1
  have hm' : b[t] = some ⟨c, .king⟩ := by rw [hm]; obtain ⟨a, k⟩ := m; simp only at king att; rw [king, att.1]
  refine ⟨t, List.mem_finRange t, hm', ?_⟩
  simp only [Board.attacked, List.any_eq_true]
  refine ⟨s, List.mem_finRange s, ?_⟩
  rw [hs]
  simp only [decide_true, Bool.true_and, List.contains_iff_mem]
  have a := att.2
  rw [Board.attacks, king] at a
  obtain ⟨d, hd, e⟩ := List.mem_filterMap.1 a
  exact List.mem_filterMap.2 ⟨(-d.1, -d.2), around_back d hd, Solve.step_back e⟩

theorem bare_never_wins {p : Position} {c : Side} (h : p.board.bare c = true) (ok : p.turn = c ∨ p.board.inCheck c = false) : ¬ Wins c p := by
  have L : HoldList c.other fun p : Position => p.board.bare c = true ∧ (p.turn = c ∨ p.board.inCheck c = false) := by
    refine ⟨?_, ?_⟩
    · rintro p ⟨h, ok⟩ t
      have t : p.turn = c.other := t
      have ok : p.board.inCheck c = false := by rcases ok with e | e; · rw [t] at e; exact absurd e (by simp)
                                                · exact e
      by_cases e : p.moves = []
      · refine Or.inl ⟨e, ?_⟩
        show p.board.inCheck p.turn = false
        rw [t]
        cases x : p.board.inCheck c.other with
        | false => rfl
        | true => rw [bare_check h x] at ok; cases ok
      · obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ e
        obtain ⟨m, hm, r⟩ := List.mem_filterMap.1 hq
        refine Or.inr ⟨q, hq, ?_, Or.inl ?_⟩
        · simp only [Position.result] at r; split at r
          · cases r
          · rw [← Option.some.inj r]; exact bare_play h hm
        · rw [Tree.result_turn r, t]; simp
    · rintro p ⟨h, _⟩ t q hq
      have t : p.turn = c := by have e := Side.eq_other_of_ne t; rw [Side.other_other] at e; exact e
      obtain ⟨m, hm, r⟩ := List.mem_filterMap.1 hq
      simp only [Position.result] at r; split at r
      · cases r
      · rename_i no
        rw [← Option.some.inj r]
        exact ⟨bare_play h hm, Or.inr (by rw [← t]; simpa using no)⟩
  simpa using L.not_wins (p := p) ⟨h, ok⟩
