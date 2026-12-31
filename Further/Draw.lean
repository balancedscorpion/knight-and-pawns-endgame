import Further.Two
import Further.Bare

/-!
# What the tables claim is true

`Claims.Keeps.holds`: if the tables can be believed (`Further/Tables.lean` says what has to be checked for that), then White doesn't win any scene
that they claim. The proof is a list that White can't leave: scenes that the tables claim, or where Black has a move to one of them.
-/

namespace Solve

open Scene

/-- Black is to move and holds: the tables claim it, or White has only his king, or Black has a move to a scene of that kind, or White has two men and Black an answer. -/
def Claims.Firm (C : Claims) (p : Position) : Prop :=
  p.turn = .black ∧ p.board.inCheck .white = false ∧ (∀ u, p.jumped = some u → u.rank = 2) ∧
    ((∃ d : Scene, d.On p.board ∧ d.Fits ∧ (d.key.bare = true ∨ C.B d = true)) ∨ (∃ q ∈ p.moves, C.Calm q) ∨ ∃ d : Scene, d.On p.board ∧ d.Fits ∧ C.Two d)

section
variable {C : Claims} {c : Scene} {b : Board}

theorem bare_scene (on : c.On b) (h : c.key.bare = true) : b.bare .white = true := by
  obtain ⟨h1, h2, h3⟩ := bare_iff.1 h
  refine Board.bare_iff.2 fun s m e side => ?_
  rcases on.white e side with ⟨_, rfl⟩ | ⟨hx, _, _⟩ | ⟨hy, _, _⟩ | ⟨hv, _⟩
  · rfl
  · exact absurd (key_x.1 h1) hx
  · exact absurd (key_y.1 h2) hy
  · have h3 : c.V = 0 := h3
    rw [h3] at hv; simp at hv

theorem not_king {t : Square} {u : Kind} (up : Up t u) : u ≠ .king := by
  rintro rfl
  rcases up with ⟨_, h⟩ | ⟨_, h⟩
  · cases h
  · rcases h with h | h | h | h <;> cases h

/-- White's king has gone to `t`, and it was legal. -/
theorem far_king {t : Square} (on : (c.kingW t).On b) (f : (c.kingW t).Fits) (calm : b.inCheck .white = false) : mem near[c.k] t = false := by
  have h := far_of on f calm
  rw [near_comm] at h
  simpa only [show (c.kingW t).K = t from rfl, show (c.kingW t).k = c.k from rfl] using h

/-- White's pawn has gone from `s` over `v` to `t`, and Black takes it in passing. -/
theorem pass_ok (hC : C.Keeps) (on : c.On b) (f : c.Fits) (hz : c.z = .pawn) (hy : c.y = .pawn) {s t v p : Square} (hs : mem c.V s = true) (sv : s.step (0, 1) = some v)
    (st : s.step (0, 2) = some t) (vn : c.man v = none) (tn : c.man t = none) (hp : mem c.O p = true) (near : p ∈ [((-1 : Int), (0 : Int)), (1, 0)].filterMap t.step)
    (hb : mem (C.aw { c.key with V := less c.V s, O := less c.O p ||| single v } c.K c.k) c.pX = true) {r : Position} (on' : (c.pawnW s t).On r.board) (f' : (c.pawnW s t).Fits)
    (board : r.board = go b s t ⟨.white, .pawn⟩) (calm : r.board.inCheck .white = false) (turn : r.turn = .black)
    (over : ∀ u, s.step (0, 1) = some u → s.step (0, 2) = some t → (∃ p, r.board[p] = some ⟨.black, .pawn⟩ ∧ u ∈ r.board.attacks ⟨.black, .pawn⟩ p) → r.jumped = some u) :
    ∃ q ∈ r.moves, C.Calm q := by
  have emptyV := free_of_empty on f (by rw [on v]; exact vn)
  have emptyT := free_of_empty on f (by rw [on t]; exact tn)
  have rs := step_iff.1 sv
  have rt := step_iff.1 st
  simp only at rs rt
  have nvt : v ≠ t := by rintro rfl; omega
  have nvs : v ≠ s := by rintro rfl; omega
  have hit : v ∈ [((-1 : Int), (-1 : Int)), (1, -1)].filterMap p.step := by
    obtain ⟨⟨x, y⟩, hd, h⟩ := List.mem_filterMap.1 near
    rw [step_iff] at h
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hd
    simp only at h
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact List.mem_filterMap.2 ⟨(1, -1), by simp, step_iff.2 ⟨by simp only; omega, by simp only; omega⟩⟩
    · exact List.mem_filterMap.2 ⟨(-1, -1), by simp, step_iff.2 ⟨by simp only; omega, by simp only; omega⟩⟩
  have oT : mem c.O t = false := emptyT.2.2.2.2.2.1
  have hO : (c.pawnW s t).O = c.O := less_of oT
  have hp' : mem (c.pawnW s t).O p = true := by rw [hO]; exact hp
  have jumped := over v sv st ⟨p, by rw [on'.O_ f' hp', foot_pawn (high_hit hit)], hit⟩
  have vv : (c.pawnW s t).man v = none := by
    rw [← on' v, board, get_go, ite_eq_right (Ne.symm nvt), ite_eq_right (Ne.symm nvs), on v]; exact vn
  obtain ⟨on2, f2, legal⟩ := pawn_pass on' f' hp' (by omega) hit vv (step_iff.2 ⟨by simp only; omega, by simp only; omega⟩ : v.step (0, 1) = some t) (by
    show mem (less c.V s ||| single t) t = true
    simp)
  have eV : less (c.pawnW s t).V t = less c.V s := by
    show less (less c.V s ||| single t) t = _
    refine word_ext fun u => ?_
    simp only [mem_less, mem_or, mem_single]
    by_cases e : t = u
    · subst e; simp [emptyT.2.1]
    · simp [e]
  have far := far_of on' f' calm
  obtain ⟨quiet, hc⟩ := calm_of hC on2 f2 far (fun _ => by
    have z' : (c.pawnW s t).z = .pawn := by show (if c.q = t then _ else c.z) = _; rw [hz]; split <;> rfl
    rw [W_none (show ({ c.pawnW s t with V := less (c.pawnW s t).V t, O := less (c.pawnW s t).O p ||| single v } : Scene).z = .pawn from z')]
    have ek : ({ c.pawnW s t with V := less (c.pawnW s t).V t, O := less (c.pawnW s t).O p ||| single v } : Scene).key = { c.key with V := less c.V s, O := less c.O p ||| single v } := by
      rw [key_none (show ({ c.pawnW s t with V := less (c.pawnW s t).V t, O := less (c.pawnW s t).O p ||| single v } : Scene).z = .pawn from z'), key_none hz, eV, hO]; rfl
    rw [ek]
    show (decide (c.key.y = .pawn) && mem (C.aw _ c.K c.k) c.pX) = true
    rw [key_y.2 hy, decide_eq_true rfl, Bool.true_and]; exact hb)
  obtain ⟨rb, rt', rj⟩ := r
  have rt' : rt' = .black := turn
  have rj : rj = some v := jumped
  subst rt' rj
  exact ⟨_, legal quiet, hc⟩

/-- Whatever White does from a scene that the tables claim, Black holds. Here he has only pawns. -/
theorem moves_solo (hC : C.Keeps) (on : c.On b) (f : c.Fits) (quiet : b.inCheck .black = false) (bare : c.key.bare = false) (hz : c.z = .pawn) (h : C.W c = true) {r : Position}
    (hr : r ∈ (⟨b, .white, none⟩ : Position).moves) : C.Firm r := by
  obtain ⟨turn, calm, jump, t, free, hk, h1⟩ := white_cases on f quiet hr
  refine ⟨turn, calm, jump, ?_⟩
  rw [W_none hz, Bool.and_eq_true, decide_eq_true_eq] at h
  have hy := key_y.1 h.1
  have hw := (hC.whiteA hz h.1 bare h.2).2
  rcases h1 with ⟨ht, e⟩ | ⟨hx, ht, e⟩ | ⟨hy', _⟩ | ⟨s, u, hs, way, up, e, over⟩
  · obtain ⟨on', f'⟩ := kingW_on on f hk free
    rw [← e] at on'
    have hd := (w_solo_king hz hy hw ht free (far_king on' f' calm))
    exact Or.inl ⟨c.kingW t, on', f', Or.inr hd⟩
  · obtain ⟨on', f'⟩ := manX_on on f hx hk free
    rw [← e] at on'
    have hd := (w_solo_man on f hz hy hw hx ht free hk)
    exact Or.inl ⟨c.manX t, on', f', Or.inr hd⟩
  · exact absurd hy hy'
  · have nk : u ≠ .king := not_king up
    rcases w_solo_pawn on f hz hy hw hs way up hk with ⟨rfl, hb⟩ | ⟨np, hx, hb⟩ | ⟨np, hx, hb⟩ | ⟨rfl, v, p, sv, st, vn, tn, hp, near, hb⟩
    · obtain ⟨on', f'⟩ := pawnW_on on f hs hk free
      rw [← e] at on'
      have hd := hb
      exact Or.inl ⟨c.pawnW s t, on', f', Or.inr hd⟩
    · obtain ⟨on', f'⟩ := newX_on on f hs hx nk np hk free
      rw [← e] at on'
      have hd := hb
      exact Or.inl ⟨c.newX s t u, on', f', Or.inr hd⟩
    · obtain ⟨on', f'⟩ := newY_on on f hs hy nk np hk free
      rw [← e] at on'
      have z' : (c.newY s t u).z = .pawn := by show (if c.q = t then _ else c.z) = _; rw [hz]; split <;> rfl
      have ho : ({ c.key.off c.x s t with y := u } : Key) = (c.newY s t u).key := by rw [key_none z', key_none hz]; rfl
      rw [ho] at hb
      exact Or.inr (Or.inr ⟨c.newY s t u, on', f', z', hx, np, hb⟩)
    · obtain ⟨on', f'⟩ := pawnW_on on f hs hk free
      have board := e
      rw [← e] at on'
      exact Or.inr (Or.inl (pass_ok hC on f hz hy hs sv st vn tn hp near hb on' f' board calm turn over))

/-- The same if he has a queen or a knight. -/
theorem moves_man (hC : C.Keeps) (on : c.On b) (f : c.Fits) (quiet : b.inCheck .black = false) (bare : c.key.bare = false) (hz : c.z ≠ .pawn) (h : C.W c = true) {r : Position}
    (hr : r ∈ (⟨b, .white, none⟩ : Position).moves) : C.Firm r := by
  obtain ⟨turn, calm, jump, t, free, hk, h1⟩ := white_cases on f quiet hr
  refine ⟨turn, calm, jump, ?_⟩
  rw [W_man hz] at h
  have hw := (hC.whiteQ hz bare h).2
  rcases h1 with ⟨ht, e⟩ | ⟨hx, ht, e⟩ | ⟨hy, ht, e⟩ | ⟨s, u, hs, way, up, e, _⟩
  · obtain ⟨on', f'⟩ := kingW_on on f hk free
    rw [← e] at on'
    obtain ⟨d, on2, f2, hd⟩ := (white_king hC hz bare hw ht free (far_king on' f' calm)).scene on' f'
    exact Or.inl ⟨d, on2, f2, Or.inr hd⟩
  · obtain ⟨on', f'⟩ := manX_on on f hx hk free
    rw [← e] at on'
    obtain ⟨d, on2, f2, hd⟩ := (white_X hC on f hz bare hw hx ht free hk).scene on' f'
    exact Or.inl ⟨d, on2, f2, Or.inr hd⟩
  · obtain ⟨on', f'⟩ := manY_on on f hy hk free
    rw [← e] at on'
    obtain ⟨d, on2, f2, hd⟩ := (white_Y hC on f hz bare hw hy ht free hk).scene on' f'
    exact Or.inl ⟨d, on2, f2, Or.inr hd⟩
  · have nk : u ≠ .king := not_king up
    rcases white_pawn f hz hw hs way up hk with ⟨rfl, hb⟩ | ⟨np, hx, hy, hb⟩ | ⟨np, hx, hy, ne, hb⟩
    · obtain ⟨on', f'⟩ := pawnW_on on f hs hk free
      rw [← e] at on'
      have hd := hb
      exact Or.inl ⟨c.pawnW s t, on', f', Or.inr hd⟩
    · obtain ⟨on', f'⟩ := newX_on on f hs hx nk np hk free
      rw [← e] at on'
      rcases hb with hb | ⟨ne, hb⟩
      · exact Or.inl ⟨c.newX s t u, on', f', Or.inr hb⟩
      · have z' : (c.newX s t u).z ≠ .pawn := by show (if c.q = t then _ else c.z) ≠ _; rw [ite_eq_right ne]; exact hz
        rcases answer_one hC on' f' z' np hy calm hb (j := r.jumped) with h | h
        · exact Or.inl ⟨c.newX s t u, on', f', Or.inr h⟩
        · rw [← turn] at h; exact Or.inr (Or.inl h)
    · obtain ⟨on', f'⟩ := newY_on on f hs hy nk np hk free
      rw [← e] at on'
      have z' : (c.newY s t u).z ≠ .pawn := by show (if c.q = t then _ else c.z) ≠ _; rw [ite_eq_right ne]; exact hz
      rcases answer hC on' f' z' hx np calm hb (j := r.jumped) with h | h
      · exact Or.inl ⟨c.newY s t u, on', f', Or.inr h⟩
      · rw [← turn] at h; exact Or.inr (Or.inl h)

/-- Theorem 13. White doesn't win what the tables claim, if they can be believed. -/
theorem Claims.Keeps.holds (hC : C.Keeps) {p : Position} (h : C.Calm p ∨ C.Firm p) : ¬ Wins .white p := by
  let S : Position → Prop := fun p => C.Calm p ∨ C.Firm p ∨ C.Wait p ∨ ¬ Wins .white p
  have ofNot : ∀ {p : Position}, ¬ Wins .white p → (Game.turn p = .black → (Game.moves p = [] ∧ Game.check p = false) ∨ ∃ q ∈ Game.moves p, S q) ∧ (Game.turn p ≠ .black → ∀ q ∈ Game.moves p, S q) := by
    intro p h
    obtain ⟨U, M, hp⟩ := (hold_iff (c := .black) (p := p)).1 h
    refine ⟨fun t => ?_, fun t q hq => Or.inr (Or.inr (Or.inr (M.not_wins (M.theirs p hp t q hq))))⟩
    rcases M.mine p hp t with s | ⟨q, hq, sq⟩
    · exact Or.inl s
    · exact Or.inr ⟨q, hq, Or.inr (Or.inr (Or.inr (M.not_wins sq)))⟩
  have L : HoldList .black S := by
    refine ⟨?_, ?_⟩
    · rintro p (⟨t', _⟩ | ⟨_, calm, jump, h⟩ | ⟨t', _⟩ | h) t
      · have t : p.turn = .black := t
        rw [t'] at t; cases t
      · rcases h with ⟨d, on, f, h⟩ | ⟨q, hq, h⟩ | ⟨d, on, f, h⟩
        · cases bare : d.key.bare with
          | true => exact (ofNot (bare_never_wins (bare_scene on bare) (Or.inr calm))).1 t
          | false =>
            have h := h.resolve_left (by simp [bare])
            obtain ⟨b, tn, j⟩ := p
            have t : tn = .black := t
            subst t
            by_cases hz : d.z = .pawn
            · rcases black_solo hC on f hz bare h calm (j := j) jump with h | ⟨q, hq, h⟩
              · exact Or.inl h
              · exact Or.inr ⟨q, hq, Or.inl h⟩
            · obtain ⟨q, hq, h⟩ := black_man hC on f hz bare h calm (j := j)
              exact Or.inr ⟨q, hq, h.elim Or.inl fun h => Or.inr (Or.inr (Or.inr h))⟩
        · exact Or.inr ⟨q, hq, Or.inl h⟩
        · obtain ⟨b, tn, j⟩ := p
          have t : tn = .black := t
          subst t
          obtain ⟨q, hq, h⟩ := black_two hC on f h calm (j := j)
          exact Or.inr ⟨q, hq, h.elim Or.inl fun h => Or.inr (Or.inr (Or.inl h))⟩
      · have t : p.turn = .black := t
        rw [t'] at t; cases t
      · exact (ofNot h).1 t
    · rintro p (⟨t', jn, quiet, d, on, f, h⟩ | ⟨t', _⟩ | ⟨t', jn, quiet, d, on, f, hz, hx, hy, h⟩ | h) t
      · cases bare : d.key.bare with
        | true => exact (ofNot (bare_never_wins (bare_scene on bare) (Or.inl t'))).2 t
        | false =>
          have h := h.resolve_left (by simp [bare])
          obtain ⟨b, tn, j⟩ := p
          have t' : tn = .white := t'
          have jn : j = none := jn
          subst t' jn
          intro q hq
          by_cases hz : d.z = .pawn
          · exact Or.inr (Or.inl (moves_solo hC on f quiet bare hz h hq))
          · exact Or.inr (Or.inl (moves_man hC on f quiet bare hz h hq))
      · exact absurd t' t
      · obtain ⟨b, tn, j⟩ := p
        have t' : tn = .white := t'
        have jn : j = none := jn
        subst t' jn
        intro q hq
        obtain ⟨h1, h2, h3, h4⟩ := moves_two on f quiet hz hx hy h hq
        exact Or.inr (Or.inl ⟨h1, h2, h3, Or.inr (Or.inr h4)⟩)
      · exact (ofNot h).2 t
  exact L.not_wins (h.imp id Or.inl)

end

end Solve
