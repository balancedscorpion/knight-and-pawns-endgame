import Further.Solo

/-!
# White has two men, and Black has only pawns

White has just made a second man, with check. If Black can't take one of the two at once and can't make a queen at once, he waits: his king steps aside
or takes a pawn, or one of his pawns moves, and the queen comes later. This file shows that what the tables claim there leads on to scenes that they claim, too.
-/

namespace Solve

open Scene

section
variable {C : Claims} {c : Scene} {b : Board} {s t : Square}

/-- White has two men, and Black has only pawns. Black is to move: he has an answer at once, or the tables claim that he holds. -/
def Claims.Two (C : Claims) (d : Scene) : Prop := d.z = .pawn ∧ d.x ≠ .pawn ∧ d.y ≠ .pawn ∧ mem (C.T d.key d.K d.k d.Y) d.X = true

/-- The same with White to move. -/
def Claims.Wait (C : Claims) (p : Position) : Prop :=
  p.turn = .white ∧ p.jumped = none ∧ p.board.inCheck .black = false ∧
    ∃ d : Scene, d.On p.board ∧ d.Fits ∧ d.z = .pawn ∧ d.x ≠ .pawn ∧ d.y ≠ .pawn ∧ whiteT C d.key d.K d.k d.X d.Y = true

/-- Black isn't in check where the tables say so. -/
theorem quiet_two (on : c.On b) (f : c.Fits) (hz : c.z = .pawn) (hx : c.x ≠ .pawn) (hy : c.y ≠ .pawn) (far : mem near[c.K] c.k = false)
    (h : mem (quietQ c.key c.K c.k c.X c.Y) c.k = true) : b.inCheck .black = false := by
  unfold quietQ at h
  split at h
  · simp at h
  rename_i pawns
  simp only [mem_and, Bool.and_eq_true] at h
  have hkb := on.k_ f
  refine on.safe f far (by have : ¬ mem (hitsW c.V) c.k = true := pawns; simpa using this) (fun _ a => ?_) (fun _ a => ?_)
  · obtain ⟨w, hwm, hfree⟩ := rides_of_attacks (full on f) hx f.one.1 a
    have h1 := h.1
    rw [ite_eq_right (mt key_x.1 hx)] at h1
    have h2 := (mem_every h1).2 (c.k, w) (by rw [show c.key.x = c.x from tie_none hz]; exact hwm)
    have e : (w &&& (single c.K ||| if c.key.y = .pawn then 0 else single c.Y) == 0) = true := by
      rw [beq_iff_eq]; apply word_ext; intro u
      rw [mem_and, mem_zero, Bool.and_eq_false_iff]
      cases o : mem w u with
      | false => exact Or.inl rfl
      | true =>
        right
        have hu := hfree u o
        rw [ite_eq_right (mt key_y.1 hy)]
        simp only [mem_or, Bool.or_eq_false_iff, mem_single, decide_eq_false_iff_not]
        exact ⟨fun e => (by rw [← e, on.K_] at hu; cases hu), fun e => by rw [← e, on.Y_ f hy] at hu; cases hu⟩
    simp only [decide_true, e, Bool.and_self, ite_true] at h2
    rw [hfree _ h2] at hkb; cases hkb
  · obtain ⟨w, hwm, hfree⟩ := rides_of_attacks (full on f) hy f.one.2.1 a
    have h1 := h.2
    rw [ite_eq_right (mt key_y.1 hy)] at h1
    have h2 := (mem_every h1).2 (c.k, w) (by rw [show c.key.y = c.y from tie_none hz]; exact hwm)
    have e : (w &&& (single c.K ||| if c.key.x = .pawn then 0 else single c.X) == 0) = true := by
      rw [beq_iff_eq]; apply word_ext; intro u
      rw [mem_and, mem_zero, Bool.and_eq_false_iff]
      cases o : mem w u with
      | false => exact Or.inl rfl
      | true =>
        right
        have hu := hfree u o
        rw [ite_eq_right (mt key_x.1 hx)]
        simp only [mem_or, Bool.or_eq_false_iff, mem_single, decide_eq_false_iff_not]
        exact ⟨fun e => (by rw [← e, on.K_] at hu; cases hu), fun e => by rw [← e, on.X_ f hx] at hu; cases hu⟩
    simp only [decide_true, e, Bool.and_self, ite_true] at h2
    rw [hfree _ h2] at hkb; cases hkb

/-- Whatever White does then, Black has an answer at once, or the tables claim that he holds. -/
theorem moves_two (on : c.On b) (f : c.Fits) (quiet : b.inCheck .black = false) (hz : c.z = .pawn) (hx : c.x ≠ .pawn) (hy : c.y ≠ .pawn)
    (h : whiteT C c.key c.K c.k c.X c.Y = true) {r : Position} (hr : r ∈ (⟨b, .white, none⟩ : Position).moves) :
    r.turn = .black ∧ r.board.inCheck .white = false ∧ (∀ u, r.jumped = some u → u.rank = 2) ∧ ∃ d : Scene, d.On r.board ∧ d.Fits ∧ C.Two d := by
  obtain ⟨turn, calm, jump, t, free, hk, h1⟩ := white_cases on f quiet hr
  refine ⟨turn, calm, jump, ?_⟩
  have zz : (if c.q = t then Kind.pawn else c.z) = .pawn := by rw [hz]; split <;> rfl
  simp only [whiteT, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨wK, wX⟩, wY⟩, wP⟩ := h
  have k0 := key_none hz
  have hq : ∀ {z}, z = Kind.pawn → c.z ≠ .pawn → c.q = t := fun _ h => absurd hz h
  obtain ⟨a1, a2, a3, a4⟩ := free
  have a3 := a3 hx
  have a4 := a4 hy
  have free : c.NotWhite t := ⟨a1, a2, fun _ => a3, fun _ => a4⟩
  have vt : mem c.key.V t = false := a2
  rcases h1 with ⟨ht, e⟩ | ⟨_, ht, e⟩ | ⟨_, ht, e⟩ | ⟨s, u, hs, way, up, e, _⟩
  · obtain ⟨on', f'⟩ := kingW_on on f hk free
    rw [← e] at on'
    have far : mem near[c.k] t = false := by have := far_of on' f' calm; rw [near_comm] at this; exact this
    have hh := wK t (by rw [get_nbrs]; exact ht)
    simp only [far, mem_or, mem_single, vt, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq, Ne.symm a1, Ne.symm hk, Ne.symm a3, Ne.symm a4, or_self, false_or] at hh
    refine ⟨c.kingW t, on', f', zz, hx, hy, ?_⟩
    have ek : (c.kingW t).key = c.key.hit t := by rw [key_none zz, k0]; rfl
    rw [ek]; exact hh
  · obtain ⟨on', f'⟩ := manX_on on f hx hk free
    rw [← e] at on'
    obtain ⟨w, hwm, hfree⟩ := rides_of_attacks (full on f) hx f.one.1 ht
    have hh := wX (t, w) (by rw [show c.key.x = c.x from tie_none hz]; exact hwm)
    simp only [not_mem_of_free hfree on.K_, not_mem_of_free hfree (on.k_ f), not_mem_of_free hfree (on.Y_ f hy), mem_or, mem_single, vt, Bool.false_or, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq,
      Ne.symm a1, Ne.symm hk, Ne.symm a4, or_self, false_or] at hh
    refine ⟨c.manX t, on', f', zz, hx, hy, ?_⟩
    have ek : (c.manX t).key = c.key.hit t := by rw [key_none zz, k0]; rfl
    rw [ek]; exact hh
  · obtain ⟨on', f'⟩ := manY_on on f hy hk free
    rw [← e] at on'
    obtain ⟨w, hwm, hfree⟩ := rides_of_attacks (full on f) hy f.one.2.1 ht
    have hh := wY (t, w) (by rw [show c.key.y = c.y from tie_none hz]; exact hwm)
    simp only [not_mem_of_free hfree on.K_, not_mem_of_free hfree (on.k_ f), not_mem_of_free hfree (on.X_ f hx), mem_or, mem_single, vt, Bool.false_or, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq,
      Ne.symm a1, Ne.symm hk, Ne.symm a3, or_self, false_or] at hh
    refine ⟨c.manY t, on', f', zz, hx, hy, ?_⟩
    have ek : (c.manY t).key = c.key.hit t := by rw [key_none zz, k0]; rfl
    rw [ek]; exact hh
  · have hh := wP s (mem_squares.2 hs)
    obtain ⟨⟨h1, h2⟩, h3⟩ := hh
    have gone : ∀ {v}, c.man v = none → mem (c.key.V ||| single c.K ||| single c.k ||| c.key.O ||| single c.X ||| single c.Y) v = false := by
      intro v e; rw [← on v] at e
      obtain ⟨nK, nV, nX, nY, free⟩ := free_of_empty on f e
      simp [show mem c.key.V v = false from nV, show mem c.key.O v = false from free.2.1, Ne.symm nK, Ne.symm free.1, Ne.symm (nX hx), Ne.symm (nY hy)]
    have key : t.rank ≠ 7 ∧ mem (C.T (c.key.pawn s t) c.K c.k c.Y) c.X = true := by
      rcases way with ⟨st, none⟩ | ⟨home, ⟨v, sv, vn⟩, st, none, r⟩ | ⟨hit, foe⟩
      · simpa only [st, gone none, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] using h1
      · refine ⟨r, ?_⟩
        simpa only [home, ne_eq, not_true_eq_false, decide_false, Bool.false_or, sv, st, gone none, gone vn] using h2
      · have o : mem c.key.O t = true := by
          cases o : mem c.O t with
          | true => exact o
          | false => exact absurd ⟨hk, o, fun h => absurd hz h⟩ foe
        simpa only [o, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] using h3 t hit
    obtain ⟨r, hT⟩ := key
    have hu : u = .pawn := by
      rcases up with ⟨_, hu⟩ | ⟨r', _⟩
      · exact hu
      · exact absurd r' r
    subst hu
    obtain ⟨on', f'⟩ := pawnW_on on f hs hk free
    rw [← e] at on'
    refine ⟨c.pawnW s t, on', f', zz, hx, hy, ?_⟩
    have ek : (c.pawnW s t).key = c.key.pawn s t := by rw [key_none zz, k0]; rfl
    rw [ek]; exact hT

/-- Black is to move there: he has a move to a scene that the tables claim. -/
theorem black_two (hC : C.Keeps) (on : c.On b) (f : c.Fits) (h : C.Two c) (calm : b.inCheck .white = false) {j : Option Square} :
    ∃ q ∈ (⟨b, .black, j⟩ : Position).moves, C.Calm q ∨ C.Wait q := by
  obtain ⟨hz, hx, hy, h⟩ := h
  have k0 := key_none hz
  unfold Claims.T at h
  split at h
  · rename_i hh; rw [on.check_pawn f hh] at calm; cases calm
  rw [mem_or, Bool.or_eq_true] at h
  have z0 : c.key.z = .pawn := by rw [k0]
  have x0 := mt key_x.1 hx
  have y0 := mt key_y.1 hy
  have h : mem (answerA C ⟨.pawn, .pawn, .pawn, c.key.V, c.key.O⟩ c.K c.k c.Y c.key.x c.key.y) c.X = true ∨ blackT C c.key c.K c.k c.X c.Y = true :=
    h.elim Or.inl (hC.blackT z0 x0 y0)
  rcases h with h | h
  · rw [k0] at h
    obtain ⟨q, hq, hc⟩ := answer_solo hC on f hz hx hy calm h (j := j)
    exact ⟨q, hq, Or.inl hc⟩
  · simp only [blackT, Bool.or_eq_true, List.any_eq_true] at h
    rcases h with ⟨t, ht, h⟩ | ⟨s, hs, h⟩
    · simp only [Bool.and_eq_true, Bool.not_eq_true', mem_or, Bool.or_eq_false_iff, mem_single, decide_eq_false_iff_not] at h
      obtain ⟨⟨⟨⟨⟨nO, nK⟩, nX⟩, nY⟩, far⟩, h⟩ := h
      rw [get_nbrs] at ht
      have free : c.NotBlack t := ⟨near_ne ht, nO, fun h => absurd hz h⟩
      obtain ⟨on', f'⟩ := kingB_on on f (Ne.symm nK) free
      have same : c.kingB t = { c with V := less c.V t, k := t } := by
        show ({ c with V := less c.V t, x := if c.X = t then .pawn else c.x, y := if c.Y = t then .pawn else c.y, k := t } : Scene) = _
        rw [ite_eq_right nX, ite_eq_right nY]
      rw [same] at on' f'
      have ek : ({ c with V := less c.V t, k := t } : Scene).key = c.key.lose t := by rw [key_none (c := { c with V := less c.V t, k := t }) hz, k0]; rfl
      have w := hC.whiteT (m := c.key.lose t) z0 x0 y0 h
      rw [← ek] at w
      have legal := quiet_two on' f' hz hx hy far w.1
      exact ⟨_, king_move on f ht free legal, Or.inr ⟨rfl, rfl, legal, { c with V := less c.V t, k := t }, on', f', hz, hx, hy, w.2⟩⟩
    · have hs : mem c.O s = true := mem_squares.1 hs
      have far := far_of on f calm
      -- where nobody stands
      have gone : ∀ {v}, mem (c.key.V ||| c.key.O ||| single c.K ||| single c.k ||| single c.X ||| single c.Y) v = false → b[v] = none := by
        intro v e
        simp only [mem_or, Bool.or_eq_false_iff, mem_single, decide_eq_false_iff_not] at e
        obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := e
        have a1 : mem c.V v = false := h1
        have a2 : mem c.O v = false := h2
        rw [on v, man, ite_eq_right (fun e => h3 e.symm), ite_eq_right (fun e => h4 e.symm), ite_eq_right (fun e => h5 e.2.symm), ite_eq_right (fun e => h6 e.2.symm),
          ite_eq_right (fun e => e.1 hz), a1, a2]; simp
      -- the scene after the move, if none of White's two men was taken
      have after : ∀ {t : Square}, t.rank ≠ 0 → t ≠ c.X → t ≠ c.Y → t ≠ c.K → c.NotBlack t → mem (C.tw ((c.key.lose t).push s t) c.K c.k c.Y) c.X = true →
          (go b s t ⟨.black, .pawn⟩).inCheck .black = false ∧ C.Wait ⟨go b s t ⟨.black, .pawn⟩, .white, none⟩ := by
        intro t n0 nX nY nK free h
        obtain ⟨on', f'⟩ := pawnB_on on f hs nK free
        rw [foot_pawn n0] at on'
        have same : c.pawnB s t = { c with V := less c.V t, O := less c.O s ||| single t } := by
          show ({ c with V := less c.V t, x := if c.X = t then .pawn else c.x, y := if c.Y = t then .pawn else c.y, O := less c.O s ||| single t } : Scene) = _
          rw [ite_eq_right (Ne.symm nX), ite_eq_right (Ne.symm nY)]
        rw [same] at on' f'
        have ek : ({ c with V := less c.V t, O := less c.O s ||| single t } : Scene).key = (c.key.lose t).push s t := by
          rw [key_none (c := { c with V := less c.V t, O := less c.O s ||| single t }) hz, k0]; rfl
        have w := hC.whiteT (m := (c.key.lose t).push s t) z0 x0 y0 h
        rw [← ek] at w
        have legal := quiet_two on' f' hz hx hy far w.1
        exact ⟨legal, rfl, rfl, legal, { c with V := less c.V t, O := less c.O s ||| single t }, on', f', hz, hx, hy, w.2⟩
      have step : ∀ {t : Square}, t.rank ≠ 0 → b[t] = none → mem (C.tw (c.key.push s t) c.K c.k c.Y) c.X = true →
          (go b s t ⟨.black, .pawn⟩).inCheck .black = false ∧ C.Wait ⟨go b s t ⟨.black, .pawn⟩, .white, none⟩ := by
        intro t n0 e h
        obtain ⟨nK, nV, nX, nY, free⟩ := free_of_empty on f e
        refine after n0 (nX hx) (nY hy) nK free ?_
        have : c.key.lose t = c.key := by show { c.key with V := less c.key.V t } = _; rw [less_of (show mem c.key.V t = false from nV)]
        rw [this]; exact h
      simp only [pushT, Bool.or_eq_true] at h
      rcases h with h | h
      · split at h
        · cases h
        rename_i t st
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
        obtain ⟨⟨e, n0⟩, h⟩ := h
        have e := gone e
        have n7 : t.rank ≠ 7 := by rw [step_iff] at st; have := rank_lt s; omega
        rcases h with h | ⟨⟨home, safe⟩, h⟩
        · obtain ⟨legal, hw⟩ := step n0 e h
          exact ⟨_, pawn_step on f hs st (by rw [← on t]; exact e) (Or.inl ⟨n0, n7, rfl⟩) legal, Or.inr hw⟩
        · split at h
          · cases h
          rename_i u su
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
          have e' := gone h.1
          obtain ⟨legal, hw⟩ := step (by have := (step_iff.1 su).2; simp only at this; omega) e' h.2
          exact ⟨_, pawn_double on f hs home st (by rw [← on t]; exact e) su (by rw [← on u]; exact e') safe legal, Or.inr hw⟩
      · obtain ⟨t, ht, h⟩ := List.any_eq_true.1 h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hV, n0⟩, h⟩ := h
        have hV : mem c.V t = true := hV
        have n7 : t.rank ≠ 7 := by
          obtain ⟨⟨x, z⟩, hd, st⟩ := List.mem_filterMap.1 ht
          rw [step_iff] at st; have := rank_lt s
          simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hd
          omega
        have o := on.V_ f hV
        have free := notBlack_of on f o rfl
        have nX : t ≠ c.X := by intro e; have := (f.atX hx).2.2.1; rw [← e, hV] at this; cases this
        have nY : t ≠ c.Y := by intro e; rw [e, on.Y_ f hy] at o; have := (Option.some.inj o); have := congrArg Man.kind this; exact hy this
        have nK : t ≠ c.K := by intro e; rw [e, on.K_] at o; cases o
        obtain ⟨legal, hw⟩ := after n0 nX nY nK free h
        exact ⟨_, pawn_takes on f hs ht ⟨_, o, rfl⟩ (Or.inl ⟨n0, n7, rfl⟩) legal, Or.inr hw⟩

end

end Solve
