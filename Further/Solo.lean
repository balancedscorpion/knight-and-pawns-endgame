import Further.Duel

/-!
# Black has only his king and his pawns

White has at most one man besides his king and his pawns, and all squares of that man are looked at all at once.
If the tables can be believed, each move of White leads to a scene that they claim, or to one where Black can take a new man of White's at once
(`solo_king`, `solo_man`, `solo_pawn`), and Black has a move to a scene that they claim (`black_solo`).
-/

namespace Solve

open Scene

section
variable {C : Claims} {c : Scene} {b : Board} {s t : Square}

/-! ## Black moves -/

theorem fit_none {m : Key} {O : UInt64} (h1 : m.z = .pawn) (h2 : m.O = O) : { m.fit .pawn with O := O } = m := by
  obtain ⟨x, y, z, V, O'⟩ := m; subst h1 h2; rfl
theorem bare_fit {m : Key} {z : Kind} {O : UInt64} : ({ m.fit z with O := O } : Key).bare = m.bare := by
  rw [Bool.eq_iff_iff, bare_iff, bare_iff]
  show tie z m.x = _ ∧ tie z m.y = _ ∧ _ ↔ _
  rw [tie_pawn, tie_pawn]; exact Iff.rfl

/-- Black has gone to `t`, and the tables claim that he holds. -/
theorem lost_solo (hy : c.y = .pawn) (_f : c.Fits) (hz : c.z = .pawn) {k q : Square} {O : UInt64} {g : Key → UInt64} (hg : ∀ m : Key, m.z = .pawn → m.O = c.O → g m = C.aw { m.fit .pawn with O := O } c.K k)
    (h : mem (lostA c.key c.K t g) c.pX = true) : lost c.key c.K c.pX c.pY t fun m X Y => C.w { m.fit .pawn with O := O } c.K k X Y q = true := by
  have ky : c.key.y = .pawn := key_y.2 hy
  have eY : c.pY = c.K := ite_eq_left hy
  unfold lostA at h
  simp only [mem_or, mem_less, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  unfold lost
  rcases h with ⟨h, ne⟩ | h
  · rw [ite_eq_right fun hh => ne hh.2, ite_eq_right fun hh => hh.1 ky]
    show C.w { (c.key.lose t).fit .pawn with O := O } c.K k c.pX c.pY q = true
    rw [w_none rfl, ← hg _ hz rfl, show ({ (c.key.lose t).fit .pawn with O := O } : Key).y = .pawn from ky]; simpa using h
  · split at h
    · rename_i hh
      simp only [mem_single, decide_eq_true_eq] at h
      rw [ite_eq_left ⟨hh.1, h⟩, eY, ky]
      show C.w { (c.key.left .pawn).fit .pawn with O := O } c.K k c.K c.K q = true
      rw [w_none rfl, ← hg _ hz rfl, show ({ (c.key.left .pawn).fit .pawn with O := O } : Key).y = .pawn from rfl]; simpa using hh.2
    · simp at h

/-- Black's king moves. -/
theorem solo_king (hC : C.Keeps) (on : c.On b) (f : c.Fits) (hz : c.z = .pawn) (hy : c.y = .pawn) (ht : t ∈ around.filterMap c.k.step) (h : mem (kingA C c.key c.K t) c.pX = true) {j : Option Square} :
    ∃ q ∈ (⟨b, .black, j⟩ : Position).moves, C.Calm q := by
  unfold kingA at h
  split at h
  · simp at h
  rename_i no; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at no
  obtain ⟨⟨n1, n2⟩, n3⟩ := no
  have free : c.NotBlack t := ⟨near_ne ht, n1, fun h => absurd hz h⟩
  obtain ⟨on', f'⟩ := kingB_on on f n3 free
  have h1 := lost_solo (C := C) (q := c.q) hy f hz (O := c.O) (k := t) (fun m e1 e2 => by rw [fit_none e1 e2]) h
  obtain ⟨legal, hc⟩ := calm_lost hC on' f' f id rfl rfl rfl rfl rfl rfl n2 (by
    have : (c.kingB t).z = .pawn := hz
    rw [this]; exact h1)
  exact ⟨_, king_move on f ht free legal, hc⟩

/-- A step to a free square, White has at most one man. -/
theorem step_solo (hC : C.Keeps) {d : Scene} {b' : Board} (on : c.On b) (f : c.Fits) (hy : c.y = .pawn) (e : b[t] = none) (on' : d.On b') (fd : d.Fits) (eK : d.K = c.K) (eV : d.V = less c.V t)
    (ex : d.x = if c.X = t then .pawn else c.x) (ey : d.y = if c.Y = t then .pawn else c.y) (eX : d.X = c.X) (eY : d.Y = c.Y) (hz : d.z = .pawn)
    (hcz : c.z = .pawn) (far : mem near[c.K] d.k = false) (h : mem (C.aw { c.key.fit .pawn with O := d.O } c.K d.k) c.pX = true) : b'.inCheck .black = false ∧ C.Calm ⟨b', .white, none⟩ := by
  refine calm_step hC on f e on' fd (fun _ => hcz) eK eV ex ey eX eY far ?_
  rw [hz, w_none rfl, show ({ c.key.fit .pawn with O := d.O } : Key).y = .pawn from key_y.2 hy]
  simpa using h

/-- A new man of Black's. -/
theorem crown_ok (hC : C.Keeps) {m : Key} {K k X : Square} (hy : m.y = .pawn) (h : mem (crownA C m K k s t) X = true) :
    ∃ z, (z = .queen ∨ z = .knight) ∧ (m.bare = false → mem (C.qw { m.fit z with O := less m.O s } K k X K) t = true) := by
  simp only [crownA, mem_or, Bool.or_eq_true] at h
  rcases h with h | h
  · exact ⟨.queen, Or.inl rfl, fun bare => hC.new (m := { m.fit .queen with O := less m.O s }) (fun h => by cases h) (show tie .queen m.y = .pawn from tie_pawn.2 hy) (bare_fit.trans bare) h⟩
  · exact ⟨.knight, Or.inr rfl, fun bare => hC.new (m := { m.fit .knight with O := less m.O s }) (fun h => by cases h) (show tie .knight m.y = .pawn from tie_pawn.2 hy) (bare_fit.trans bare) h⟩

theorem empty_solo (on : c.On b) (hz : c.z = .pawn) (hy : c.y = .pawn) (h : mem (c.key.V ||| c.key.O ||| single c.K ||| single c.k) t = false) (ne : t ≠ c.pX) : b[t] = none := by
  simp only [mem_or, Bool.or_eq_false_iff, mem_single, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have a1 : mem c.V t = false := h1
  have a2 : mem c.O t = false := h2
  rw [on t, man, ite_eq_right (fun e => h3 e.symm), ite_eq_right (fun e => h4 e.symm), ite_eq_right (fun e => ne (by rw [pX_of e.1]; exact e.2)), ite_eq_right (fun e => e.1 hy),
    ite_eq_right (fun e => e.1 hz), a1, a2]; simp

/-- White's one man stands on `t`. -/
theorem lost_X (hx : c.x ≠ .pawn) (hy : c.y = .pawn) (e : t = c.pX) {P : Key → Square → Square → Prop} (h : P (c.key.left .pawn) c.K c.K) : lost c.key c.K c.pX c.pY t P := by
  unfold lost
  rw [ite_eq_left ⟨mt key_x.1 hx, e⟩, show c.key.y = .pawn from key_y.2 hy, show c.pY = c.K from ite_eq_left hy]; exact h

/-- One of Black's pawns moves; he has only pawns, and White has at most one man. -/
theorem solo_push (hC : C.Keeps) (on : c.On b) (f : c.Fits) (hz : c.z = .pawn) (hy : c.y = .pawn) (bare : c.key.bare = false) (far : mem near[c.K] c.k = false) (hs : mem c.O s = true)
    (h : mem (pushA C c.key c.K c.k s) c.pX = true) {j : Option Square} : ∃ q ∈ (⟨b, .black, j⟩ : Position).moves, C.Calm q := by
  have hr : ∀ {o : Option Square} {g : Square → UInt64}, mem (match o with | none => 0 | some t => g t) c.pX = true → ∃ t, o = some t ∧ mem (g t) c.pX = true := by
    intro o g h; cases o with
    | none => simp at h
    | some t => exact ⟨t, rfl, h⟩
  have eY : c.pY = c.K := ite_eq_left hy
  have push : ∀ t, ({ c.key.fit .pawn with O := (c.pawnB s t).O } : Key) = c.key.push s t := by
    intro t; rw [key_none hz]; rfl
  have pushed : ∀ {m : Key} {t}, m.z = .pawn → m.O = c.O → ({ m.fit c.z with O := less c.O s ||| single t } : Key) = m.push s t := by
    intro m t h1 h2
    obtain ⟨x, y, z, V, O'⟩ := m; subst h1 h2; rw [hz]; rfl
  unfold pushA at h
  rw [mem_or, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨t, st, h⟩ := hr h
    split at h
    · simp at h
    rename_i n1; have n1 : mem (c.key.V ||| c.key.O ||| single c.K ||| single c.k) t = false := by simpa using n1
    have n7 : t.rank ≠ 7 := by
      rw [step_iff] at st; have := s.isLt; have := rank_lt s; omega
    split at h
    · rename_i r0
      simp only [mem_less, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
      have e := empty_solo on hz hy n1 h.2
      obtain ⟨nK, nV, nX, nY, free⟩ := free_of_empty on f e
      obtain ⟨z, hzz, hw⟩ := crown_ok hC (key_y.2 hy) h.1
      have nz : z ≠ .pawn := by rintro rfl; revert hzz; decide
      obtain ⟨on', f'⟩ := crown_on (z := z) on f hs hz (by rintro rfl; revert hzz; decide) nz nK free
      obtain ⟨legal, hc⟩ := calm_step hC on f e on' f' (fun h => absurd h nz) rfl rfl rfl rfl rfl rfl far ((w_man nz).trans (by rw [eY]; exact hw bare))
      exact ⟨_, pawn_step on f hs st (by rw [← on t]; exact e) (Or.inr ⟨r0, hzz⟩) legal, hc⟩
    rename_i n0
    rw [mem_or, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [mem_less, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
      have e := empty_solo on hz hy n1 h.2
      obtain ⟨nK, nV, nX, nY, free⟩ := free_of_empty on f e
      obtain ⟨on', f'⟩ := pawnB_on on f hs nK free
      rw [foot_pawn n0] at on'
      obtain ⟨legal, hc⟩ := step_solo hC on f hy e on' f' rfl rfl rfl rfl rfl rfl hz hz far (by rw [push]; exact h.1)
      exact ⟨_, pawn_step on f hs st (by rw [← on t]; exact e) (Or.inl ⟨n0, n7, rfl⟩) legal, hc⟩
    · split at h
      · rename_i hh
        obtain ⟨u, su, h⟩ := hr h
        split at h
        · simp at h
        rename_i n2
        simp only [mem_less, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
        have e1 := empty_solo on hz hy n1 h.1.2
        have e := empty_solo on hz hy (by simpa using n2) h.2
        obtain ⟨nK, nV, nX, nY, free⟩ := free_of_empty on f e
        obtain ⟨on', f'⟩ := pawnB_on on f hs nK free
        rw [foot_pawn (show u.rank ≠ 0 by have := (step_iff.1 su).2; have := hh.1; simp only at *; omega)] at on'
        obtain ⟨legal, hc⟩ := step_solo hC on f hy e on' f' rfl rfl rfl rfl rfl rfl hz hz far (by rw [push]; exact h.1.1)
        exact ⟨_, pawn_double on f hs hh.1 st (by rw [← on t]; exact e1) su (by rw [← on u]; exact e) hh.2 legal, hc⟩
      · simp at h
  · obtain ⟨t, ht, h⟩ := mem_gather.1 h
    have n7 : t.rank ≠ 7 := by
      obtain ⟨⟨x, z⟩, hd, st⟩ := List.mem_filterMap.1 ht
      rw [step_iff] at st; have := rank_lt s
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hd
      omega
    split at h
    · simp at h
    rename_i no; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at no
    obtain ⟨⟨nO, nK⟩, nk⟩ := no
    have free : c.NotBlack t := ⟨nk, nO, fun h => absurd hz h⟩
    split at h
    · rename_i r0
      split at h
      · rename_i hh
        have hx := mt key_x.2 hh.1
        have e : t = c.pX := by simpa using h
        obtain ⟨z, hzz, hw⟩ := crown_ok hC (m := c.key.left .pawn) rfl hh.2
        have nz : z ≠ .pawn := by rintro rfl; revert hzz; decide
        obtain ⟨on', f'⟩ := crown_on (z := z) on f hs hz (by rintro rfl; revert hzz; decide) nz nK free
        obtain ⟨legal, hc⟩ := calm_left hC on' f' f (fun h => absurd h nz) rfl rfl rfl rfl rfl rfl far (lost_X hx hy e fun bare => (w_man nz).trans (hw bare))
        exact ⟨_, pawn_takes on f hs ht ⟨_, by rw [e, pX_of hx]; exact on.X_ f hx, rfl⟩ (Or.inr ⟨r0, hzz⟩) legal, hc⟩
      · simp at h
    rename_i n0
    obtain ⟨on', f'⟩ := pawnB_on on f hs nK free
    rw [foot_pawn n0] at on'
    split at h
    · rename_i hV; have hV : mem c.V t = true := hV
      have ne : t ≠ c.pX := by
        rintro e
        by_cases hx : c.x = .pawn
        · rw [show c.pX = c.K from ite_eq_left hx] at e; exact nK e
        · rw [pX_of hx] at e; have := (f.atX hx).2.2.1; rw [← e, hV] at this; cases this
      obtain ⟨legal, hc⟩ := calm_lost hC on' f' f id rfl rfl rfl rfl rfl rfl far (by
        unfold lost
        rw [ite_eq_right fun hh => ne hh.2, ite_eq_right fun hh => hh.1 (key_y.2 hy)]
        show C.w { (c.key.lose t).fit c.z with O := less c.O s ||| single t } c.K c.k c.pX c.pY c.q = true
        rw [pushed hz rfl]
        rw [w_none (show ((c.key.lose t).push s t).z = .pawn from hz), show ((c.key.lose t).push s t).y = .pawn from key_y.2 hy]
        simp only [decide_true, Bool.true_and]; exact h)
      exact ⟨_, pawn_takes on f hs ht ⟨_, on.V_ f hV, rfl⟩ (Or.inl ⟨n0, n7, rfl⟩) legal, hc⟩
    · split at h
      · rename_i hh
        have hx := mt key_x.2 hh.1
        have e : t = c.pX := by simpa using h
        obtain ⟨legal, hc⟩ := calm_lost hC on' f' f id rfl rfl rfl rfl rfl rfl far (lost_X hx hy e (by
          show C.w { (c.key.left .pawn).fit c.z with O := less c.O s ||| single t } c.K c.k c.K c.K c.q = true
          rw [pushed hz rfl]
          rw [w_none (show ((c.key.left .pawn).push s t).z = .pawn from hz), show ((c.key.left .pawn).push s t).y = .pawn from rfl]
          simp only [decide_true, Bool.true_and]; exact hh.2))
        exact ⟨_, pawn_takes on f hs ht ⟨_, by rw [e, pX_of hx]; exact on.X_ f hx, rfl⟩ (Or.inl ⟨n0, n7, rfl⟩) legal, hc⟩
      · simp at h

/-- Which moves a black pawn has doesn't depend on White's last move, if that one can't be taken in passing. -/
theorem pawnMoves_jump {j : Option Square} (no : ∀ t ∈ b.attacks ⟨.black, .pawn⟩ s, j ≠ some t) {mv : Move} (hm : mv ∈ (⟨b, .black, j⟩ : Position).pawnMoves s) :
    mv ∈ (⟨b, .black, none⟩ : Position).pawnMoves s := by
  simp only [Position.pawnMoves, List.mem_append] at hm ⊢
  rcases hm with hm | hm
  · exact Or.inl hm
  · obtain ⟨t, ht, hm⟩ := List.mem_flatMap.1 hm
    refine Or.inr (List.mem_flatMap.2 ⟨t, ht, ?_⟩)
    cases hy : b[t] with
    | none => simp [hy, no t ht] at hm
    | some y => simp only [hy] at hm ⊢; exact hm

theorem moves_jump {j : Option Square} (no : ∀ s, b[s] = some ⟨.black, .pawn⟩ → ∀ t ∈ b.attacks ⟨.black, .pawn⟩ s, j ≠ some t) {q : Position} (hq : q ∈ (⟨b, .black, j⟩ : Position).moves) :
    q ∈ (⟨b, .black, none⟩ : Position).moves := by
  obtain ⟨mv, hm, r⟩ := List.mem_filterMap.1 hq
  refine List.mem_filterMap.2 ⟨mv, ?_, r⟩
  obtain ⟨s, hs, hm⟩ := List.mem_flatMap.1 hm
  refine List.mem_flatMap.2 ⟨s, hs, ?_⟩
  simp only at hm ⊢
  cases hx : b[s] with
  | none => simp [hx] at hm
  | some x =>
    simp only [hx] at hm ⊢
    by_cases side : x.side = .black
    · simp only [side, ne_eq, not_true_eq_false, ite_false] at hm ⊢
      by_cases pawn : x.kind = .pawn
      · simp only [pawn, ite_true] at hm ⊢
        exact pawnMoves_jump (no s (by rw [hx]; obtain ⟨_, _⟩ := x; cases side; cases pawn; rfl)) hm
      · simp only [pawn, ite_false] at hm ⊢; exact hm
    · simp [side] at hm

/-- Black has no move, whatever White's last move was, and he isn't in check. -/
theorem stuck_spec (on : c.On b) (_f : c.Fits) (hz : c.z = .pawn) (hy : c.y = .pawn) (h : stuck c.key c.K c.k c.pX = true) {j : Option Square} (hj : ∀ u, j = some u → u.rank = 2) :
    (⟨b, .black, j⟩ : Position).moves = [] ∧ b.inCheck .black = false := by
  have e : (Vector.ofFn (Scene.man ⟨c.key.x, .pawn, .pawn, c.key.V, c.key.O, c.K, c.k, c.pX, c.K, c.K⟩) : Board) = b := by
    apply Vector.ext; intro i hi
    have o : b[i] = c.man ⟨i, hi⟩ := on ⟨i, hi⟩
    rw [Vector.getElem_ofFn, o]
    have kx : c.key.x = c.x := tie_none hz
    by_cases hx : c.x = .pawn
    · simp [man, hx, hy, hz, Scene.key, tie]
    · simp [man, hx, hy, hz, Scene.key, pX, tie]
  unfold stuck at h
  rw [e] at h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_iff] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, h2⟩
  rw [List.eq_nil_iff_forall_not_mem]; intro q hq
  have := moves_jump (fun s hs t ht ej => ?_) hq
  · rw [h3] at this; cases this
  · have r2 := hj t ej
    obtain ⟨⟨x, z⟩, hd, st⟩ := List.mem_filterMap.1 ht
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, Side.forward] at hd
    rw [step_iff] at st
    have r3 : s.rank = 3 := by omega
    have hO : mem c.O s = true := by
      rcases on.black hs rfl with ⟨_, e⟩ | ⟨hz', _⟩ | ⟨hO, _⟩
      · cases e
      · exact absurd hz hz'
      · exact hO
    have : mem (c.key.O &&& 0xFF000000) s = true := by
      rw [mem_and, show mem c.key.O s = true from hO, Bool.true_and]
      exact (by decide : ∀ s : Square, s.rank = 3 → mem 0xFF000000 s = true) s r3
    rw [h1] at this; simp at this

/-- Black has only his king and his pawns, and the tables claim that he holds. Then he has a move to a scene that they claim as well, or he is stalemated. -/
theorem black_solo (hC : C.Keeps) (on : c.On b) (f : c.Fits) (hz : c.z = .pawn) (bare : c.key.bare = false) (h : C.B c = true) (calm : b.inCheck .white = false)
    {j : Option Square} (hj : ∀ u, j = some u → u.rank = 2) :
    ((⟨b, .black, j⟩ : Position).moves = [] ∧ b.inCheck .black = false) ∨ ∃ q ∈ (⟨b, .black, j⟩ : Position).moves, C.Calm q := by
  rw [B_none hz, Bool.and_eq_true, decide_eq_true_eq] at h
  have hy := key_y.1 h.1
  rcases hC.blackA (show c.key.z = .pawn from hz) h.1 bare h.2 with h | h
  · right
    unfold blackA at h
    split at h
    · rename_i o; rw [on.check_pawn f o] at calm; cases calm
    simp only [mem_or, Bool.or_eq_true, mem_gather] at h
    rcases h with ⟨t, ht, h⟩ | ⟨s, hs, h⟩
    · exact solo_king hC on f hz hy (by rw [get_nbrs] at ht; exact ht) h
    · exact solo_push hC on f hz hy bare (far_of on f calm) (mem_squares.1 hs) h
  · exact Or.inl (stuck_spec on f hz hy h hj)

/-! ## White moves -/

/-- White's king has moved. -/
theorem w_solo_king (hz : c.z = .pawn) (hy : c.y = .pawn) (hw : mem (whiteA C c.key c.K c.k) c.pX = true)
    (ht : t ∈ around.filterMap c.K.step) (free : c.NotWhite t) (far : mem near[c.k] t = false) : C.B (c.kingW t) = true := by
  obtain ⟨a1, a2, a3, a4⟩ := free
  have hw := (mem_every hw).1
  have h : mem (every (fun t => if mem near[c.k] t || mem c.key.V t then all else
      if c.key.x = .pawn then (if mem (C.ab (c.key.hit t) t c.k) t then all else 0) else single t ||| C.ab (c.key.hit t) t c.k) nbrs[c.K] all) c.pX = true := by
    by_cases hx : c.key.x = .pawn
    · rw [ite_eq_left hx] at hw; exact hw
    · rw [ite_eq_right hx, mem_and, Bool.and_eq_true] at hw; exact hw.1
  have h := (mem_every h).2 t (by rw [get_nbrs]; exact ht)
  rw [ite_eq_right (by rw [far, show mem c.key.V t = false from a2]; simp)] at h
  have e : (c.kingW t).z = .pawn := by show (if c.q = t then _ else c.z) = _; rw [hz]; split <;> rfl
  have ek : (c.kingW t).key = c.key.hit t := by rw [key_none e, key_none hz]; rfl
  rw [B_none e, ek, show (c.key.hit t).y = .pawn from key_y.2 hy]
  simp only [decide_true, Bool.true_and]
  split at h
  · rename_i hx
    have : (c.kingW t).pX = t := ite_eq_left (key_x.1 hx)
    rw [this]
    split at h
    · rename_i hh; exact hh
    · simp at h
  · rename_i hx; have hx := mt key_x.2 hx
    have : (c.kingW t).pX = c.pX := by simp [pX, Scene.kingW, Scene.hit, hx]
    rw [this]
    simp only [mem_or, mem_single, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact absurd (by rw [h, pX_of hx]) (a3 hx)
    · exact h

/-- White's man has moved. -/
theorem w_solo_man (on : c.On b) (f : c.Fits) (hz : c.z = .pawn) (hy : c.y = .pawn) (hw : mem (whiteA C c.key c.K c.k) c.pX = true)
    (hx : c.x ≠ .pawn) (ht : t ∈ b.attacks ⟨.white, c.x⟩ c.X) (free : c.NotWhite t) (hk : t ≠ c.k) : C.B (c.manX t) = true := by
  obtain ⟨a1, a2, a3, a4⟩ := free
  have hw := (mem_every hw).1
  rw [ite_eq_right (mt key_x.1 hx), mem_and, Bool.and_eq_true] at hw
  have h := hw.2
  rw [pX_of hx] at h
  have e : (c.manX t).z = .pawn := by show (if c.q = t then _ else c.z) = _; rw [hz]; split <;> rfl
  have ek : (c.manX t).key = c.key.hit t := by rw [key_none e, key_none hz]; rfl
  have e1 : (c.manX t).pX = t := by simp [pX, manX, Scene.hit, hx]
  rw [B_none e, ek, show (c.key.hit t).y = .pawn from key_y.2 hy, e1]
  simp only [decide_true, Bool.true_and]
  cases o : mem (C.ab (c.key.hit t) c.K c.k) t with
  | true => exact o
  | false =>
    exfalso
    have bad : mem ((~~~(c.key.V ||| c.key.O ||| single c.K ||| single c.k) &&& ~~~C.ab c.key c.K c.k) ||| gather (fun t => if mem (C.ab (c.key.hit t) c.K c.k) t then 0 else single t) (squares c.key.O)) t = true := by
      by_cases hO : mem c.key.O t = true
      · rw [mem_or, Bool.or_eq_true]; right
        exact mem_gather.2 ⟨t, mem_squares.2 hO, by simp [o]⟩
      · have hO : mem c.key.O t = false := by simpa using hO
        have same : c.key.hit t = c.key := by
          show (⟨_, _, _, _, less c.key.O t⟩ : Key) = _
          rw [less_of hO]
        rw [same] at o
        simp [o, hO, show mem c.key.V t = false from a2, Ne.symm a1, Ne.symm hk]
    have := goes_of_attacks hx f.one.1 (occ := c.key.V ||| c.key.O ||| single c.K ||| single c.k) (X := c.X) (b := b) (o := .white) (by
      intro u hu
      simp only [mem_or, Bool.or_eq_true, mem_single, decide_eq_true_eq] at hu
      rcases hu with (hu | rfl) | rfl
      · exact full on f u (by rw [mem_or, Bool.or_eq_true]; exact hu)
      · rw [on.K_]; simp
      · rw [on.k_ f]; simp) (by
      obtain ⟨h1, h2, h3, h4⟩ := f.atX hx
      simp [show mem c.key.V c.X = false from h3, show mem c.key.O c.X = false from h4, Ne.symm h1, Ne.symm h2]) bad ht
    rw [mem_not, show c.key.x = c.x from tie_none hz, this] at h; cases h

/-- What comes after a white pawn's move from `s` to `t`, where it is `u`: White has at most one man, or Black has an answer to the second one,
    or he takes the pawn in passing. -/
def Claims.PawnA (C : Claims) (c : Scene) (s t : Square) (u : Kind) : Prop :=
  (u = .pawn ∧ C.B (c.pawnW s t) = true) ∨ (u ≠ .pawn ∧ c.x = .pawn ∧ C.B (c.newX s t u) = true) ∨
  (u ≠ .pawn ∧ c.x ≠ .pawn ∧ mem (C.T { c.key.off c.x s t with y := u } c.K c.k t) c.X = true) ∨
  (u = .pawn ∧ ∃ v p, s.step (0, 1) = some v ∧ s.step (0, 2) = some t ∧ c.man v = none ∧ c.man t = none ∧ mem c.O p = true ∧ p ∈ [((-1 : Int), (0 : Int)), (1, 0)].filterMap t.step ∧
    mem (C.aw { c.key with V := less c.V s, O := less c.O p ||| single v } c.K c.k) c.pX = true)

theorem w_solo_plain (hz : c.z = .pawn) (hy : c.y = .pawn) {u : Kind} (up : Up t u)
    (h : mem (if t.rank = 7 then newA C c.key c.K c.k s t else C.ab (c.key.pawn s t) c.K c.k) c.pX = true) : C.PawnA c s t u := by
  have zz : (if c.q = t then Kind.pawn else c.z) = .pawn := by rw [hz]; split <;> rfl
  rcases up with ⟨r, rfl⟩ | ⟨r, hu⟩
  · rw [ite_eq_right r] at h
    refine Or.inl ⟨rfl, ?_⟩
    have e : (c.pawnW s t).z = .pawn := zz
    have ek : (c.pawnW s t).key = c.key.pawn s t := by rw [key_none e, key_none hz]; rfl
    rw [B_none e, ek, show (c.key.pawn s t).y = .pawn from key_y.2 hy]
    simp only [decide_true, Bool.true_and]; exact h
  · have np : u ≠ .pawn := by rintro rfl; revert hu; decide
    rw [ite_eq_left r] at h
    unfold newA at h
    split at h
    · rename_i hx; have hx := key_x.1 hx
      refine Or.inr (Or.inl ⟨np, hx, ?_⟩)
      have e : (c.newX s t u).z = .pawn := zz
      have e1 : (c.newX s t u).pX = t := by simp [pX, newX, Scene.hit, np]
      have e3 : (c.newX s t u).key = c.key.off u s t := by
        rw [key_none e, key_none hz]
        show (⟨u, c.y, .pawn, _, _⟩ : Key) = ⟨u, .pawn, .pawn, _, _⟩
        rw [hy]; rfl
      rw [B_none e, e1, e3, show (c.key.off u s t).y = .pawn from rfl]
      simp only [decide_true, Bool.true_and]
      split at h
      · rename_i hh; exact List.all_eq_true.1 hh u (mem_news.2 hu)
      · simp at h
    · rename_i hx; have hx := mt key_x.2 hx
      refine Or.inr (Or.inr (Or.inl ⟨np, hx, ?_⟩))
      rw [pX_of hx, show c.key.x = c.x from tie_none hz] at h
      exact (mem_every h).2 u (mem_news.2 hu)

/-- A white pawn has moved. -/
theorem w_solo_pawn (on : c.On b) (f : c.Fits) (hz : c.z = .pawn) (hy : c.y = .pawn) (hw : mem (whiteA C c.key c.K c.k) c.pX = true)
    (hs : mem c.V s = true) (way : c.Way s t) {u : Kind} (up : Up t u) (hk : t ≠ c.k) : C.PawnA c s t u := by
  have h := (mem_every hw).2 s (mem_squares.2 hs)
  clear hw
  have gone : ∀ {v}, c.man v = none → mem (c.key.V ||| c.key.O ||| single c.K ||| single c.k) v = false ∧ v ≠ c.pX := by
    intro v e; rw [← on v] at e
    obtain ⟨nK, nV, nX, nY, free⟩ := free_of_empty on f e
    refine ⟨by simp [show mem c.key.V v = false from nV, show mem c.key.O v = false from free.2.1, Ne.symm nK, Ne.symm free.1], ?_⟩
    by_cases hx : c.x = .pawn
    · rw [show c.pX = c.K from ite_eq_left hx]; exact nK
    · rw [pX_of hx]; exact nX hx
  unfold pawnA at h
  simp only [mem_and, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rcases way with ⟨st, none⟩ | ⟨home, ⟨v, sv, vn⟩, st, none, r⟩ | ⟨hit, foe⟩
  · obtain ⟨g1, g2⟩ := gone none
    simp only [st, g1, Bool.false_eq_true, ite_false, mem_or, mem_single, Bool.or_eq_true, decide_eq_true_eq] at h1
    exact w_solo_plain hz hy up (h1.resolve_left g2)
  · obtain ⟨g1, g2⟩ := gone none
    obtain ⟨g3, g4⟩ := gone vn
    simp only [home, ite_true, sv, st, g1, g3, Bool.or_self, Bool.false_eq_true, ite_false, mem_or, mem_single, Bool.or_eq_true, decide_eq_true_eq] at h2
    rcases h2 with ((h2 | h2) | h2) | h2
    · exact absurd h2 g4
    · exact absurd h2 g2
    · refine w_solo_plain hz hy up ?_
      rw [ite_eq_right r]; exact h2
    · obtain ⟨p, hp, h2⟩ := mem_gather.1 h2
      split at h2
      · rename_i hO
        have hu : u = .pawn := by
          rcases up with ⟨_, hu⟩ | ⟨r', _⟩
          · exact hu
          · exact absurd r' r
        exact Or.inr (Or.inr (Or.inr ⟨hu, v, p, sv, st, vn, none, hO, hp, h2⟩))
      · simp at h2
  · have h3 := (mem_every h3).2 t hit
    have o : mem c.O t = true := by
      cases o : mem c.O t with
      | true => rfl
      | false => exact absurd ⟨hk, o, fun h => absurd hz h⟩ foe
    rw [ite_eq_left (show mem c.key.O t = true from o)] at h3
    exact w_solo_plain hz hy up h3

/-- White has two men, one of them new; Black has only pawns, and he takes one of the two at once, or a pawn becomes a queen or a knight. -/
theorem answer_solo (hC : C.Keeps) (on : c.On b) (f : c.Fits) (hz : c.z = .pawn) (hx : c.x ≠ .pawn) (hy : c.y ≠ .pawn) (calm : b.inCheck .white = false)
    (h : mem (answerA C ⟨.pawn, .pawn, .pawn, c.V, c.O⟩ c.K c.k c.Y c.x c.y) c.X = true) {j : Option Square} : ∃ q ∈ (⟨b, .black, j⟩ : Position).moves, C.Calm q := by
  have far := far_of on f calm
  have two := f.two hx hy
  have fX := f.atX hx
  have fY := f.atY hy
  have kx := mt key_x.1 hx
  have ky := mt key_y.1 hy
  have k0 := key_none hz
  have freeX : c.NotBlack c.X := ⟨fX.2.1, fX.2.2.2, fun h => absurd hz h⟩
  have freeY : c.NotBlack c.Y := ⟨fY.2.1, fY.2.2.2, fun h => absurd hz h⟩
  have lx : ∀ {P : Key → Square → Square → Prop}, P ⟨c.y, .pawn, .pawn, c.V, c.O⟩ c.Y c.K → lost c.key c.K c.pX c.pY c.X P := by
    intro P h; unfold lost; rw [ite_eq_left ⟨kx, (pX_of hx).symm⟩, pY_of hy, k0]; exact h
  have ly : ∀ {P : Key → Square → Square → Prop}, P ⟨c.x, .pawn, .pawn, c.V, c.O⟩ c.X c.K → lost c.key c.K c.pX c.pY c.Y P := by
    intro P h; unfold lost; rw [ite_eq_right fun hh => two (by rw [hh.2, pX_of hx]), ite_eq_left ⟨ky, (pY_of hy).symm⟩, pX_of hx, k0]; exact h
  unfold answerA at h
  simp only [mem_or, Bool.or_eq_true, mem_gather] at h
  rcases h with (h | ⟨X, hX, h⟩) | ⟨s, hs, h | h⟩
  · split at h
    · rename_i n; simp only [Bool.and_eq_true, Bool.not_eq_true'] at n
      obtain ⟨on', f'⟩ := kingB_on on f fY.1 freeY
      obtain ⟨legal, hc⟩ := calm_lost hC on' f' f id rfl rfl rfl rfl rfl rfl n.2 (ly (by
        show C.w { Key.fit ⟨c.x, .pawn, .pawn, c.V, c.O⟩ c.z with O := c.O } c.K c.Y c.X c.K c.q = true
        rw [hz, w_none rfl]
        show (decide (tie .pawn .pawn = .pawn) && mem (C.aw _ c.K c.Y) c.X) = true
        simp only [tie_none, decide_true, Bool.true_and]; exact h))
      exact ⟨_, king_move on f (mem_near.1 n.1) freeY legal, hc⟩
    · simp at h
  · split at h
    · rename_i n; simp only [Bool.and_eq_true, Bool.not_eq_true'] at n
      simp only [mem_single, decide_eq_true_eq] at h; subst h
      obtain ⟨on', f'⟩ := kingB_on on f fX.1 freeX
      obtain ⟨legal, hc⟩ := calm_lost hC on' f' f id rfl rfl rfl rfl rfl rfl n.1 (lx (by
        show C.w { Key.fit ⟨c.y, .pawn, .pawn, c.V, c.O⟩ c.z with O := c.O } c.K c.X c.Y c.K c.q = true
        rw [hz, w_none rfl]
        show (decide (tie .pawn .pawn = .pawn) && mem (C.aw _ c.K c.X) c.Y) = true
        simp only [tie_none, decide_true, Bool.true_and]; exact n.2))
      exact ⟨_, king_move on f (by rw [get_nbrs] at hX; exact hX) freeX legal, hc⟩
    · simp at h
  · obtain ⟨X, hX, h⟩ := h
    have hs : mem c.O s = true := mem_squares.1 hs
    have pick : ∀ {p : Prop} [Decidable p], mem (if p then single X else 0) c.X = true → p ∧ X = c.X := by
      intro p _ h; split at h
      · rename_i hp; exact ⟨hp, by simpa using h⟩
      · simp at h
    replace h := pick h
    by_cases hp : X = c.X
    · have n := h.1
      subst hp
      have n7 : c.X.rank ≠ 7 := by
        obtain ⟨⟨x, z⟩, hd, st⟩ := List.mem_filterMap.1 hX
        rw [step_iff] at st; have := rank_lt s
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hd
        omega
      split at n
      · rename_i r0
        obtain ⟨z, hzz, hw⟩ := crown_ok hC (m := Key.left ⟨.pawn, .pawn, .pawn, c.V, c.O⟩ c.y) rfl n
        have nz : z ≠ .pawn := by rintro rfl; revert hzz; decide
        have nb : Key.bare (Key.left ⟨.pawn, .pawn, .pawn, c.V, c.O⟩ c.y) = false := by
          rw [← Bool.not_eq_true, bare_iff]; exact fun hh => hy hh.1
        obtain ⟨on', f'⟩ := crown_on (z := z) on f hs hz (by rintro rfl; revert hzz; decide) nz fX.1 freeX
        obtain ⟨legal, hc⟩ := calm_lost hC on' f' f (fun h => absurd h nz) rfl rfl rfl rfl rfl rfl far (lx ((w_man nz).trans (hw nb)))
        exact ⟨_, pawn_takes on f hs hX ⟨_, on.X_ f hx, rfl⟩ (Or.inr ⟨r0, hzz⟩) legal, hc⟩
      · rename_i n0
        obtain ⟨on', f'⟩ := pawnB_on on f hs fX.1 freeX
        rw [foot_pawn n0] at on'
        obtain ⟨legal, hc⟩ := calm_lost hC on' f' f id rfl rfl rfl rfl rfl rfl far (lx (by
          show C.w { Key.fit ⟨c.y, .pawn, .pawn, c.V, c.O⟩ c.z with O := less c.O s ||| single c.X } c.K c.k c.Y c.K c.q = true
          rw [hz, w_none rfl]
          show (decide (tie .pawn .pawn = .pawn) && mem (C.aw _ c.K c.k) c.Y) = true
          simp only [tie_none, decide_true, Bool.true_and]; exact n))
        exact ⟨_, pawn_takes on f hs hX ⟨_, on.X_ f hx, rfl⟩ (Or.inl ⟨n0, n7, rfl⟩) legal, hc⟩
    · exact absurd h.2 hp
  · have hs : mem c.O s = true := mem_squares.1 hs
    split at h
    · simp at h
    rename_i v st
    split at h
    · rename_i hh; obtain ⟨r0, hv⟩ := hh
      obtain ⟨X, _, h⟩ := mem_gather.1 h
      split at h
      · rename_i n; obtain ⟨ne, n⟩ := n
        simp only [mem_single, decide_eq_true_eq] at h; subst h
        simp only [Bool.or_eq_false_iff, mem_single, decide_eq_false_iff_not] at hv
        obtain ⟨⟨⟨⟨v1, v2⟩, v3⟩, v4⟩, v5⟩ := hv
        have e : b[v] = none := by
          rw [on v, man, ite_eq_right (fun e => v3 e.symm), ite_eq_right (fun e => v4 e.symm), ite_eq_right (fun e => ne e.2.symm), ite_eq_right (fun e => v5 e.2.symm),
            ite_eq_right (fun e => e.1 hz), v1, v2]; simp
        obtain ⟨nK, _, _, _, free⟩ := free_of_empty on f e
        have done : ∀ z, (z = .queen ∨ z = .knight) → mem (C.qw ⟨cov c.x, cov c.y, z, c.V, less c.O s⟩ c.K c.k c.X c.Y) v = true → ∃ q ∈ (⟨b, .black, j⟩ : Position).moves, C.Calm q := by
          intro z hzz h
          have nz : z ≠ .pawn := by rintro rfl; revert hzz; decide
          obtain ⟨on', f'⟩ := crown_on (z := z) on f hs hz (by rintro rfl; revert hzz; decide) nz nK free
          obtain ⟨legal, hc⟩ := calm_step hC on f e on' f' (fun h => absurd h nz) rfl rfl rfl rfl rfl rfl far (by
            rw [w_man nz, k0, pX_of hx, pY_of hy]
            show mem (C.qw ⟨tie z c.x, tie z c.y, z, c.V, less c.O s⟩ c.K c.k c.X c.Y) v = true
            rw [tie_man nz, tie_man nz]; exact h)
          exact ⟨_, pawn_step on f hs st (by rw [← on v]; exact e) (Or.inr ⟨r0, hzz⟩) legal, hc⟩
        rcases n with n | n
        · exact done .queen (Or.inl rfl) n
        · exact done .knight (Or.inr rfl) n
      · simp at h
    · simp at h

end

end Solve
