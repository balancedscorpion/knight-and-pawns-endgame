import Further.Tables

/-!
# Black has a queen or a knight

If the tables can be believed (`Claims.Keeps`), then each move of White from a scene that they claim leads to a scene where Black holds,
or where he has an answer that they claim (`white_king` … `white_pawn`, `answer`), and Black has a move to a scene that they claim (`black_man`).
This file is about scenes where Black has a queen or a knight; `Further/Solo.lean` is about those where he has neither.
-/

namespace Solve

open Scene

theorem goes_of_attacks {b : Board} {occ g : UInt64} {o : Side} {x : Kind} {X t : Square} (h1 : x ≠ .pawn) (h2 : x ≠ .king) (full : ∀ u, mem occ u = true → b[u] ≠ none) (hX : mem occ X = false)
    (ht : mem g t = true) (h : t ∈ b.attacks ⟨o, x⟩ X) : mem (goes x occ g) X = true := by
  cases x with
  | pawn => exact absurd rfl h1
  | king => exact absurd rfl h2
  | queen => exact slides_of_attacks full (Or.inl rfl) hX ht h
  | knight => exact hop_mem ht h
  | rook => exact slidesR_of_attacks full hX ht h
  | bishop => exact slidesB_of_attacks full hX ht h

theorem mem_every_if {α : Type} {p : Prop} [Decidable p] {f : α → UInt64} {l : List α} {a : UInt64} {q : Square} (h : mem (if p then a else every f l a) q = true) :
    mem a q = true ∧ (¬ p → ∀ e ∈ l, mem (f e) q = true) := by
  split at h
  · rename_i hp; exact ⟨h, fun no => absurd hp no⟩
  · obtain ⟨h1, h2⟩ := mem_every h; exact ⟨h1, fun _ => h2⟩

/-- `cov` leaves a man a man. -/
theorem cov_pawn {x : Kind} : cov x = .pawn ↔ x = .pawn := by cases x <;> decide
theorem cov_king {x : Kind} : cov x = .king ↔ x = .king := by cases x <;> decide
theorem cov_cov {x : Kind} : cov (cov x) = cov x := by cases x <;> rfl
theorem like_cov {x : Kind} : x ∈ like (cov x) := by cases x <;> decide
theorem tie_man {z x : Kind} (h : z ≠ .pawn) : tie z x = cov x := ite_eq_right h
theorem tie_none {z x : Kind} (h : z = .pawn) : tie z x = x := ite_eq_left h
theorem tie_pawn {z x : Kind} : tie z x = .pawn ↔ x = .pawn := by unfold tie; split; exact Iff.rfl; exact cov_pawn
theorem tie_tie {z x : Kind} : tie z (tie z x) = tie z x := by unfold tie; split; rfl; exact cov_cov
theorem mem_news {u : Kind} : u ∈ news ↔ u = .queen ∨ u = .rook ∨ u = .bishop ∨ u = .knight := by simp [news]

/-- A queen attacks what a rook or a bishop attacks. -/
theorem attacks_cov {b : Board} {c : Side} {x : Kind} {s t : Square} (h : t ∈ b.attacks ⟨c, x⟩ s) : t ∈ b.attacks ⟨c, cov x⟩ s := by
  cases x with
  | rook => obtain ⟨d, hd, hl⟩ := List.mem_flatMap.1 h; exact List.mem_flatMap.2 ⟨d, (by decide : ∀ d ∈ straight, d ∈ around) d hd, hl⟩
  | bishop => obtain ⟨d, hd, hl⟩ := List.mem_flatMap.1 h; exact List.mem_flatMap.2 ⟨d, (by decide : ∀ d ∈ diagonal, d ∈ around) d hd, hl⟩
  | _ => exact h

section
variable {C : Claims} {c : Scene} {b : Board} {s t : Square}

theorem less_of {a : UInt64} (h : mem a t = false) : less a t = a := by
  apply word_ext; intro s; rw [mem_less]
  by_cases e : t = s
  · subst e; simp [h]
  · simp [e]

theorem near_comm {s t : Square} : mem near[s] t = mem near[t] s := by
  rw [Bool.eq_iff_iff, mem_near, mem_near]; exact ⟨near_symm, near_symm⟩

theorem w_man {m : Key} {K k X Y q : Square} (hz : m.z ≠ .pawn) : C.w m K k X Y q = mem (C.qw m K k X Y) q := ite_eq_left hz
theorem w_none {m : Key} {K k X Y q : Square} (hz : m.z = .pawn) : C.w m K k X Y q = (decide (m.y = .pawn) && mem (C.aw m K k) X) := ite_eq_right fun h => h hz
theorem B_man (hz : c.z ≠ .pawn) : C.B c = mem (C.qb c.key c.K c.k c.pX c.pY) c.q := ite_eq_left hz
theorem W_man (hz : c.z ≠ .pawn) : C.W c = mem (C.qw c.key c.K c.k c.pX c.pY) c.q := ite_eq_left hz
theorem B_none (hz : c.z = .pawn) : C.B c = (decide (c.key.y = .pawn) && mem (C.ab c.key c.K c.k) c.pX) := ite_eq_right fun h => h hz
theorem W_none (hz : c.z = .pawn) : C.W c = (decide (c.key.y = .pawn) && mem (C.aw c.key c.K c.k) c.pX) := ite_eq_right fun h => h hz

theorem bare_iff {m : Key} : m.bare = true ↔ m.x = .pawn ∧ m.y = .pawn ∧ m.V = 0 := by
  simp [Key.bare, and_assoc]

theorem key_x : c.key.x = .pawn ↔ c.x = .pawn := tie_pawn
theorem key_y : c.key.y = .pawn ↔ c.y = .pawn := tie_pawn
theorem pX_of (h : c.x ≠ .pawn) : c.pX = c.X := ite_eq_right h
theorem pY_of (h : c.y ≠ .pawn) : c.pY = c.Y := ite_eq_right h
theorem key_man (hz : c.z ≠ .pawn) : c.key = ⟨cov c.x, cov c.y, c.z, c.V, c.O⟩ := by unfold Scene.key; rw [tie_man hz, tie_man hz]
theorem key_none (hz : c.z = .pawn) : c.key = ⟨c.x, c.y, .pawn, c.V, c.O⟩ := by unfold Scene.key; rw [tie_none hz, tie_none hz, hz]

/-- Whether White has only his king doesn't depend on Black's men. -/
theorem bare_key : c.key.bare = false ↔ ¬ (c.x = .pawn ∧ c.y = .pawn ∧ c.V = 0) := by
  rw [← Bool.not_eq_true, bare_iff, key_x, key_y]; exact Iff.rfl

theorem bare_of {d : Scene} (h : c.key.bare = false) (h1 : d.x = c.x) (h2 : d.y = c.y) (h3 : d.V = c.V) : d.key.bare = false := by
  rw [bare_key] at h ⊢; rw [h1, h2, h3]; exact h

theorem mem_stay {m : Key} {v : Square} (h : mem m.stay v = true) : mem m.O v = true ∧ v.rank = 0 := by
  have first : ∀ v : Square, mem 0xFF v = true → v.rank = 0 := by decide +kernel
  rw [Key.stay, mem_and, Bool.and_eq_true] at h
  exact ⟨h.1, first v h.2⟩

/-- Black has lost his man, and the queen on `v`, who has stayed on the first rank, is his man now. -/
def Scene.next (c : Scene) (v : Square) : Scene := { c with z := .queen, q := v, O := less c.O v }

theorem next_on {v : Square} (h : c.On b) (f : c.Fits) (hz : c.z = .pawn) (hv : mem c.O v = true) (r : v.rank = 0) : (c.next v).On b ∧ (c.next v).Fits := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := f
  have q := foot_queen r
  constructor
  · intro u; have := h u; have := h10 u; simp only [man, Scene.next, mem_less] at *; grind (splits := 24)
  · constructor <;> simp only [Scene.next, mem_less] at * <;> grind (splits := 24)

/-- The tables claim this scene, or they do if that queen counts as Black's man. -/
def Claims.Held (C : Claims) (c : Scene) : Prop := C.B c = true ∨ (c.z = .pawn ∧ ∃ v, mem c.O v = true ∧ v.rank = 0 ∧ C.B (c.next v) = true)

theorem Claims.Held.scene (h : C.Held c) (on : c.On b) (f : c.Fits) : ∃ d : Scene, d.On b ∧ d.Fits ∧ C.B d = true := by
  rcases h with h | ⟨hz, v, hv, r, h⟩
  · exact ⟨c, on, f, h⟩
  · obtain ⟨on', f'⟩ := next_on on f hz hv r; exact ⟨_, on', f', h⟩

/-- Where Black's man has been taken on `t`, or not, after a move of White to `t`. -/
theorem B_of_after (hC : C.Keeps) {d : Scene} {z : Kind} (hz : z ≠ .pawn) (hb : d.key.bare = false) {w : UInt64} {q : Square} (h : mem (after w d.k t) q = true)
    (hw : w = C.qb ⟨cov d.x, cov d.y, z, d.V, d.O⟩ d.K d.k d.pX d.pY) (hd : d.z = if q = t then .pawn else z) (hq : d.q = q) : C.Held d := by
  subst hw hq
  rcases mem_after.1 h with ⟨ne, h⟩ | ⟨e, h⟩
  · rw [ite_eq_right ne] at hd
    subst hd
    left; rw [B_man hz, key_man hz]; exact h
  · rw [ite_eq_left e] at hd
    have nb : Key.bare ⟨cov d.x, cov d.y, z, d.V, d.O⟩ = false := by
      rw [← Bool.not_eq_true, bare_iff]; rw [bare_key] at hb
      exact fun hh => hb ⟨cov_pawn.1 hh.1, cov_pawn.1 hh.2.1, hh.2.2⟩
    rcases hC.gone (m := ⟨cov d.x, cov d.y, z, d.V, d.O⟩) hz nb h with ⟨h1, h2⟩ | hh
    rotate_left
    · obtain ⟨v, hv, h⟩ := List.any_eq_true.1 hh
      obtain ⟨hv, r⟩ := mem_stay (mem_squares.1 hv)
      refine Or.inr ⟨hd, v, hv, r, ?_⟩
      have n : (d.next v).z ≠ .pawn := by simp [Scene.next]
      rw [B_man n, key_man n]; exact h
    left
    have hy : d.y = .pawn := cov_pawn.1 h1
    have h2 := h2 d.x like_cov
    have ek : Key.alone ⟨cov d.x, cov d.y, z, d.V, d.O⟩ d.x = d.key := by
      rw [key_none hd, hy]; rfl
    rw [ek] at h2
    rw [B_none hd, key_y.2 hy]; simpa using h2

/-- White's king has moved. -/
theorem white_king (hC : C.Keeps) (hz : c.z ≠ .pawn) (bare : c.key.bare = false) (hw : mem (whiteQ C c.key c.K c.k c.pX c.pY) c.q = true)
    (ht : t ∈ around.filterMap c.K.step) (free : c.NotWhite t) (far : mem near[c.k] t = false) : C.Held (c.kingW t) := by
  obtain ⟨a1, a2, a3, a4⟩ := free
  have h4 := (mem_every (mem_every_if (mem_every_if (mem_every hw).1).1).1).2 t (by rw [get_nbrs]; exact ht)
  clear hw
  have n1 : ¬ (mem near[c.k] t || mem c.key.V t || (decide (c.key.x ≠ .pawn) && decide (t = c.pX)) || (decide (c.key.y ≠ .pawn) && decide (t = c.pY))) = true := by
    simp only [far, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and]
    refine ⟨⟨by show ¬ mem c.V t = true; simp [a2], fun hx e => ?_⟩, fun hy e => ?_⟩
    · exact a3 (mt key_x.2 hx) (by rw [e, pX_of (mt key_x.2 hx)])
    · exact a4 (mt key_y.2 hy) (by rw [e, pY_of (mt key_y.2 hy)])
  rw [ite_eq_right n1] at h4
  refine B_of_after hC (d := c.kingW t) (q := c.q) hz (bare_of bare rfl rfl rfl) h4 ?_ rfl rfl
  · have ek : c.key.hit t = ⟨cov c.x, cov c.y, c.z, c.V, less c.O t⟩ := by rw [key_man hz]; rfl
    rw [ek]
    show C.qb ⟨cov c.x, cov c.y, c.z, c.V, less c.O t⟩ t c.k _ _ = C.qb ⟨cov c.x, cov c.y, c.z, c.V, less c.O t⟩ t c.k _ _
    congr 1
    · by_cases hx : c.x = .pawn
      · rw [ite_eq_left (key_x.2 hx)]; simp [pX, Scene.kingW, Scene.hit, hx]
      · rw [ite_eq_right (mt key_x.1 hx), pX_of hx]; simp [pX, Scene.kingW, Scene.hit, hx]
    · by_cases hy : c.y = .pawn
      · rw [ite_eq_left (key_y.2 hy)]; simp [pY, Scene.kingW, Scene.hit, hy]
      · rw [ite_eq_right (mt key_y.1 hy), pY_of hy]; simp [pY, Scene.kingW, Scene.hit, hy]

/-- What stands on the board: the squares of `V` and `O` are full. -/
theorem full (on : c.On b) (f : c.Fits) : ∀ u, mem (c.key.V ||| c.key.O) u = true → b[u] ≠ none := by
  intro u hu
  rw [mem_or, Bool.or_eq_true] at hu
  rcases hu with hu | hu
  · rw [on.V_ f hu]; simp
  · rw [on.O_ f hu]; simp

theorem not_mem_of_free {w : UInt64} {u : Square} {m : Man} (free : ∀ u, mem w u = true → b[u] = none) (h : b[u] = some m) : mem w u = false := by
  cases e : mem w u with
  | false => rfl
  | true => rw [free u e] at h; cases h

/-- White's first man has moved. -/
theorem white_X (hC : C.Keeps) (on : c.On b) (f : c.Fits) (hz : c.z ≠ .pawn) (bare : c.key.bare = false) (hw : mem (whiteQ C c.key c.K c.k c.pX c.pY) c.q = true)
    (hx : c.x ≠ .pawn) (ht : t ∈ b.attacks ⟨.white, c.x⟩ c.X) (free : c.NotWhite t) (hk : t ≠ c.k) : C.Held (c.manX t) := by
  obtain ⟨a1, a2, a3, a4⟩ := free
  obtain ⟨w, hwm, hfree⟩ := rides_of_attacks (full on f) (mt cov_pawn.1 hx) (mt cov_king.1 f.one.1) (attacks_cov ht)
  have h4 := (mem_every_if (mem_every_if (mem_every hw).1).1).2 (mt key_x.1 hx) (t, w) (by rw [pX_of hx, show c.key.x = cov c.x from tie_man hz]; exact hwm)
  clear hw
  have n1 : ¬ (decide (t = c.K) || decide (t = c.k) || mem c.key.V t || mem w c.K || mem w c.k || (decide (c.key.y ≠ .pawn) && (decide (t = c.pY) || mem w c.pY))) = true := by
    simp only [not_mem_of_free hfree on.K_, not_mem_of_free hfree (on.k_ f), Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and]
    refine ⟨⟨⟨a1, hk⟩, by show ¬ mem c.V t = true; simp [a2]⟩, fun hy => ?_⟩
    have hy := mt key_y.2 hy
    rw [pY_of hy]
    exact ⟨a4 hy, by simp [not_mem_of_free hfree (on.Y_ f hy)]⟩
  rw [ite_eq_right n1, mem_or, not_mem_of_free hfree (on.q_ f hz), Bool.false_or] at h4
  refine B_of_after hC (d := c.manX t) (q := c.q) hz (bare_of bare rfl rfl rfl) h4 ?_ rfl rfl
  · have ek : c.key.hit t = ⟨cov c.x, cov c.y, c.z, c.V, less c.O t⟩ := by rw [key_man hz]; rfl
    rw [ek]
    show C.qb ⟨cov c.x, cov c.y, c.z, c.V, less c.O t⟩ c.K c.k _ _ = C.qb ⟨cov c.x, cov c.y, c.z, c.V, less c.O t⟩ c.K c.k _ _
    congr 1
    simp [pX, manX, Scene.hit, hx]

/-- White's second man has moved. -/
theorem white_Y (hC : C.Keeps) (on : c.On b) (f : c.Fits) (hz : c.z ≠ .pawn) (bare : c.key.bare = false) (hw : mem (whiteQ C c.key c.K c.k c.pX c.pY) c.q = true)
    (hy : c.y ≠ .pawn) (ht : t ∈ b.attacks ⟨.white, c.y⟩ c.Y) (free : c.NotWhite t) (hk : t ≠ c.k) : C.Held (c.manY t) := by
  obtain ⟨a1, a2, a3, a4⟩ := free
  obtain ⟨w, hwm, hfree⟩ := rides_of_attacks (full on f) (mt cov_pawn.1 hy) (mt cov_king.1 f.one.2.1) (attacks_cov ht)
  have h4 := (mem_every_if (mem_every hw).1).2 (mt key_y.1 hy) (t, w) (by rw [pY_of hy, show c.key.y = cov c.y from tie_man hz]; exact hwm)
  clear hw
  have n1 : ¬ (decide (t = c.K) || decide (t = c.k) || mem c.key.V t || mem w c.K || mem w c.k || (decide (c.key.x ≠ .pawn) && (decide (t = c.pX) || mem w c.pX))) = true := by
    simp only [not_mem_of_free hfree on.K_, not_mem_of_free hfree (on.k_ f), Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and]
    refine ⟨⟨⟨a1, hk⟩, by show ¬ mem c.V t = true; simp [a2]⟩, fun hx => ?_⟩
    have hx := mt key_x.2 hx
    rw [pX_of hx]
    exact ⟨a3 hx, by simp [not_mem_of_free hfree (on.X_ f hx)]⟩
  rw [ite_eq_right n1, mem_or, not_mem_of_free hfree (on.q_ f hz), Bool.false_or] at h4
  refine B_of_after hC (d := c.manY t) (q := c.q) hz (bare_of bare rfl rfl rfl) h4 ?_ rfl rfl
  · have ek : c.key.hit t = ⟨cov c.x, cov c.y, c.z, c.V, less c.O t⟩ := by rw [key_man hz]; rfl
    rw [ek]
    show C.qb ⟨cov c.x, cov c.y, c.z, c.V, less c.O t⟩ c.K c.k _ _ = C.qb ⟨cov c.x, cov c.y, c.z, c.V, less c.O t⟩ c.K c.k _ _
    congr 1
    simp [pY, manY, Scene.hit, hy]

/-- A free square isn't in `menOf`. -/
theorem men_free (f : c.Fits) {u : Square} (h : c.man u = none) : mem (menOf c.key c.K c.k c.pX c.pY) u = false := by
  have e : c.On (Vector.ofFn c.man) := fun s => by simp
  have hu : (Vector.ofFn c.man : Board)[u] = none := by rw [e u]; exact h
  cases o : mem (menOf c.key c.K c.k c.pX c.pY) u with
  | false => rfl
  | true =>
    exfalso
    simp only [menOf, mem_or, mem_single, Bool.or_eq_true, decide_eq_true_eq] at o
    rcases o with ((((o | o) | o) | o) | o) | o
    · rw [e.V_ f o] at hu; cases hu
    · rw [e.O_ f o] at hu; cases hu
    · rw [← o, e.K_] at hu; cases hu
    · rw [← o, e.k_ f] at hu; cases hu
    · split at o
      · simp at o
      · rename_i hx; have hx := mt key_x.2 hx
        simp only [mem_single, decide_eq_true_eq, pX_of hx] at o; rw [← o, e.X_ f hx] at hu; cases hu
    · split at o
      · simp at o
      · rename_i hy; have hy := mt key_y.2 hy
        simp only [mem_single, decide_eq_true_eq, pY_of hy] at o; rw [← o, e.Y_ f hy] at hu; cases hu

theorem men_queen (f : c.Fits) (hz : c.z ≠ .pawn) : mem (menOf c.key c.K c.k c.pX c.pY) c.q = false := by
  obtain ⟨h1, h2, h3, h4⟩ := f.atq hz
  simp only [menOf, mem_or, mem_single, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  refine ⟨⟨⟨⟨⟨h3, h4⟩, fun e => h1 e.symm⟩, fun e => h2 e.symm⟩, ?_⟩, ?_⟩
  · split
    · simp
    · rename_i hx; have hx := mt key_x.2 hx
      simp only [mem_single, decide_eq_false_iff_not, pX_of hx]; exact fun e => f.qX hz hx e.symm
  · split
    · simp
    · rename_i hy; have hy := mt key_y.2 hy
      simp only [mem_single, decide_eq_false_iff_not, pY_of hy]; exact fun e => f.qY hz hy e.symm

/-- What comes after a white pawn's move from `s` to `t`, where it is `u`. -/
def Claims.Pawn (C : Claims) (c : Scene) (s t : Square) (u : Kind) : Prop :=
  (u = .pawn ∧ C.B (c.pawnW s t) = true) ∨ (u ≠ .pawn ∧ c.x = .pawn ∧ c.y = .pawn ∧ (C.B (c.newX s t u) = true ∨
    (c.q ≠ t ∧ mem (answers C (c.newX s t u).key c.K c.k (c.newX s t u).pX (c.newX s t u).pY) c.q = true))) ∨
  (u ≠ .pawn ∧ c.x ≠ .pawn ∧ c.y = .pawn ∧ c.q ≠ t ∧ mem (answers C (c.newY s t u).key c.K c.k (c.newY s t u).pX (c.newY s t u).pY) c.q = true)

theorem cov_new {u : Kind} (h : u = .queen ∨ u = .rook ∨ u = .bishop ∨ u = .knight) : cov u = .queen ∨ cov u = .knight := by
  rcases h with rfl | rfl | rfl | rfl <;> decide

/-- Black's man isn't on `t`: he is still there after the pawn's move. -/
theorem pawn_plain (hz : c.z ≠ .pawn) {u : Kind} (up : Up t u) (ne : c.q ≠ t)
    (h : mem (if t.rank = 7 then newQ C c.key c.K c.k c.pX s t else C.qb (c.key.pawn s t) c.K c.k c.pX c.pY) c.q = true) : C.Pawn c s t u := by
  have zz : (if c.q = t then Kind.pawn else c.z) = c.z := ite_eq_right ne
  rcases up with ⟨r, rfl⟩ | ⟨r, hu⟩
  · rw [ite_eq_right r] at h
    refine Or.inl ⟨rfl, ?_⟩
    have e : (c.pawnW s t).z = c.z := zz
    have ek : (c.pawnW s t).key = c.key.pawn s t := by
      show (⟨_, _, (c.pawnW s t).z, _, _⟩ : Key) = _
      rw [e]; rfl
    rw [B_man (by rw [e]; exact hz), ek]; exact h
  · have np : u ≠ .pawn := by rintro rfl; revert hu; decide
    rw [ite_eq_left r, newQ] at h
    split at h
    · simp at h
    rename_i hy; have hy := key_y.1 (Classical.not_not.1 hy)
    split at h
    · rename_i hx; have hx := key_x.1 hx
      refine Or.inr (Or.inl ⟨np, hx, hy, Or.inr ⟨ne, ?_⟩⟩)
      have e : (c.newX s t u).z = c.z := zz
      have e1 : (c.newX s t u).pX = t := by simp [pX, newX, Scene.hit, np]
      have e2 : (c.newX s t u).pY = c.K := by simp [pY, newX, Scene.hit, hy]
      have e3 : (c.newX s t u).key = c.key.off (cov u) s t := by
        rw [key_man (by rw [e]; exact hz), e]
        show (⟨cov u, cov c.y, c.z, _, _⟩ : Key) = ⟨cov u, .pawn, c.z, _, _⟩
        rw [hy]; rfl
      rw [e1, e2, e3]
      simp only [mem_and, Bool.and_eq_true] at h
      rcases cov_new hu with e | e <;> rw [e]
      · exact h.1
      · exact h.2
    · rename_i hx; have hx := mt key_x.2 hx
      refine Or.inr (Or.inr ⟨np, hx, hy, ne, ?_⟩)
      have e : (c.newY s t u).z = c.z := zz
      have e1 : (c.newY s t u).pX = c.X := by simp [pX, newY, Scene.hit, hx]
      have e2 : (c.newY s t u).pY = t := by simp [pY, newY, Scene.hit, np]
      have e3 : (c.newY s t u).key = { c.key.off c.key.x s t with y := cov u } := by
        rw [key_man (by rw [e]; exact hz), e, key_man hz]; rfl
      rw [e1, e2, e3]
      rw [pX_of hx] at h
      simp only [mem_and, Bool.and_eq_true] at h
      rcases cov_new hu with e | e <;> rw [e]
      · exact h.1
      · exact h.2

/-- White's pawn takes Black's man. -/
theorem pawn_queen (hz : c.z ≠ .pawn) {u : Kind} (up : Up t u) (e : c.q = t) (h : noQueen C c.key c.K c.k c.pX s t = true) : C.Pawn c s t u := by
  have zz : (if c.q = t then Kind.pawn else c.z) = .pawn := ite_eq_left e
  unfold noQueen at h
  split at h
  · cases h
  rename_i hy; have hy := key_y.1 (Classical.not_not.1 hy)
  rcases up with ⟨r, rfl⟩ | ⟨r, hu⟩
  · rw [ite_eq_left r] at h
    refine Or.inl ⟨rfl, ?_⟩
    have e : (c.pawnW s t).z = .pawn := zz
    have ek : (c.pawnW s t).key = (c.key.pawn s t).alone c.x := by
      rw [key_none e, key_man hz]
      show (⟨c.x, c.y, .pawn, _, _⟩ : Key) = ⟨c.x, cov c.y, .pawn, _, _⟩
      rw [hy]; rfl
    rw [B_none e, ek, show ((c.key.pawn s t).alone c.x).y = .pawn from key_y.2 hy]; simp only [decide_true, Bool.true_and]
    exact List.all_eq_true.1 h c.x (by rw [show c.key.x = cov c.x from tie_man hz]; exact like_cov)
  · have np : u ≠ .pawn := by rintro rfl; revert hu; decide
    rw [ite_eq_right (by simp [r])] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hx := key_x.1 h.1
    refine Or.inr (Or.inl ⟨np, hx, hy, Or.inl ?_⟩)
    have e : (c.newX s t u).z = .pawn := zz
    have e1 : (c.newX s t u).pX = t := by simp [pX, newX, Scene.hit, np]
    have e3 : (c.newX s t u).key = (c.key.off u s t).alone u := by
      rw [key_none e]
      show (⟨u, c.y, .pawn, _, _⟩ : Key) = ⟨u, .pawn, .pawn, _, _⟩
      rw [hy]; rfl
    rw [B_none e, e1, e3, show ((c.key.off u s t).alone u).y = .pawn from rfl]
    simp only [decide_true, Bool.true_and]
    exact List.all_eq_true.1 h.2 u (mem_news.2 hu)

/-- A white pawn has moved. -/
theorem white_pawn (f : c.Fits) (hz : c.z ≠ .pawn) (hw : mem (whiteQ C c.key c.K c.k c.pX c.pY) c.q = true)
    (hs : mem c.V s = true) (way : c.Way s t) {z : Kind} (up : Up t z) (hk : t ≠ c.k) : C.Pawn c s t z := by
  have h := (mem_every hw).2 s (mem_squares.2 hs)
  clear hw
  have manq : c.man c.q ≠ none := by
    have e : c.On (Vector.ofFn c.man) := fun s => by simp
    rw [← e c.q, e.q_ f hz]; simp
  have ne : ∀ {u}, c.man u = none → c.q ≠ u := fun h e => manq (by rw [e]; exact h)
  unfold pawnQ at h
  simp only [mem_and, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rcases way with ⟨st, none⟩ | ⟨home, ⟨u, su, un⟩, st, none, r⟩ | ⟨hit, foe⟩
  · simp only [st, men_free f none, Bool.false_eq_true, ite_false, mem_or, mem_single, Bool.or_eq_true, decide_eq_true_eq] at h1
    exact pawn_plain hz up (ne none) (h1.resolve_left fun e => ne none e.symm)
  · simp only [home, ite_true, su, st, men_free f none, men_free f un, Bool.or_self, Bool.false_eq_true, ite_false, mem_or, mem_single, Bool.or_eq_true, decide_eq_true_eq] at h2
    refine pawn_plain hz up (ne none) ?_
    rw [ite_eq_right r]
    rcases h2 with (h2 | h2) | h2
    · exact absurd h2.symm (ne un)
    · exact absurd h2.symm (ne none)
    · exact h2
  · have h3 := (mem_every h3).2 t hit
    by_cases o : mem c.O t = true
    · have o' : mem c.key.O t = true := o
      simp only [o', ite_true] at h3
      refine pawn_plain hz up (fun e => ?_) h3
      have := (f.atq hz).2.2.2; rw [e, o] at this; cases this
    · have tq : t = c.q := by
        apply Classical.byContradiction; intro no
        exact foe ⟨hk, by simpa using o, fun _ => no⟩
      have o' : ¬ mem c.key.O t = true := o
      have m : mem (menOf c.key c.K c.k c.pX c.pY) t = false := by rw [tq]; exact men_queen f hz
      simp only [o', m, Bool.false_eq_true, ite_false, mem_or, mem_not, mem_single, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h3
      rcases h3 with h3 | h3
      · exact absurd tq h3
      · split at h3
        · rename_i n; exact pawn_queen hz up tq.symm n
        · simp at h3

/-! ## Black moves -/

/-- White is to move, and the tables claim that Black holds, or White has only his king. -/
def Claims.Calm (C : Claims) (p : Position) : Prop :=
  p.turn = .white ∧ p.jumped = none ∧ p.board.inCheck .black = false ∧ ∃ d : Scene, d.On p.board ∧ d.Fits ∧ (d.key.bare = true ∨ C.W d = true)

/-- The same scene, with White's two men in the other order. -/
def Scene.swap (c : Scene) : Scene := { c with x := c.y, y := c.x, X := c.Y, Y := c.X }

theorem swap_on (h : c.On b) (f : c.Fits) : c.swap.On b ∧ c.swap.Fits := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := f
  constructor
  · intro u; have := h u; simp only [man, Scene.swap] at *; grind (splits := 24)
  · exact ⟨h1, h2, h3, h5, h4, fun a b e => h6 b a e.symm, h7, h9, h8, h10, h11.2.1, h11.1, h11.2.2⟩

/-- Black's man `z` doesn't come or go without a reason: what a key says about White's men fits him. -/
def Key.Good (m : Key) : Prop := tie m.z m.x = m.x ∧ tie m.z m.y = m.y
theorem key_good : c.key.Good := ⟨tie_tie, tie_tie⟩

/-- If Black's man (or that he has none) stays, the kinds in the key stay, too; if he gets one, the queen stands for rook and bishop from now on. -/
theorem tie_step {z z' x x' : Kind} (e : x' = x) (h : z' = .pawn → z = .pawn) : tie z' x' = tie z' (tie z x) := by
  subst e
  by_cases h' : z' = .pawn
  · rw [tie_none h', tie_none h', tie_none (h h')]
  · rw [tie_man h', tie_man h']
    by_cases h2 : z = .pawn
    · rw [tie_none h2]
    · rw [tie_man h2, cov_cov]

/-- Black has gone to `t`. White's men are renamed if the first one has been taken. -/
theorem lost_spec {d : Scene} {b' : Board} (on : d.On b') (fd : d.Fits) (f : c.Fits) (hzz : d.z = .pawn → c.z = .pawn) (eK : d.K = c.K) (eV : d.V = less c.V t)
    (ex : d.x = if c.X = t then .pawn else c.x) (ey : d.y = if c.Y = t then .pawn else c.y) (eX : d.X = c.X) (eY : d.Y = c.Y)
    {P : Key → Square → Square → Prop} (h : lost c.key c.K c.pX c.pY t P) :
    ∃ (d' : Scene) (m : Key), d'.On b' ∧ d'.Fits ∧ d'.z = d.z ∧ d'.q = d.q ∧ d'.K = d.K ∧ d'.k = d.k ∧ m.O = c.O ∧ d'.key = { m.fit d.z with O := d.O } ∧ P m d'.pX d'.pY := by
  unfold lost at h
  split at h
  · rename_i hh; obtain ⟨hx, e⟩ := hh; have hx := mt key_x.2 hx
    rw [pX_of hx] at e; subst e
    obtain ⟨on', f'⟩ := swap_on on fd
    have x' : d.x = .pawn := by rw [ex, ite_eq_left rfl]
    have y' : d.y = c.y := by
      rw [ey]; split
      · rename_i e; exact Classical.byContradiction fun hy => f.two hx (Ne.symm hy) e.symm
      · rfl
    refine ⟨d.swap, c.key.left c.key.y, on', f', rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · show (⟨tie d.z d.y, tie d.z d.x, d.z, d.V, d.O⟩ : Key) = ⟨tie d.z (tie c.z c.y), tie d.z .pawn, d.z, c.V, d.O⟩
      rw [x', eV, less_of (f.atX hx).2.2.1, tie_step y' hzz]
    · have e1 : d.swap.pX = c.pY := by simp [pX, pY, Scene.swap, y', eY, eK]
      have e2 : d.swap.pY = c.K := by simp [pY, Scene.swap, x', eK]
      rw [e1, e2]; exact h
  rename_i no
  have x' : d.x = c.x := by
    rw [ex]; split
    · rename_i e; exact Classical.byContradiction fun hx => no ⟨mt key_x.1 (Ne.symm hx), by rw [pX_of (Ne.symm hx), e]⟩
    · rfl
  have e1 : d.pX = c.pX := by simp [pX, x', eX, eK]
  split at h
  · rename_i hh; obtain ⟨hy, e⟩ := hh; have hy := mt key_y.2 hy
    rw [pY_of hy] at e; subst e
    have y' : d.y = .pawn := by rw [ey, ite_eq_left rfl]
    refine ⟨d, c.key.left c.key.x, on, fd, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · show (⟨tie d.z d.x, tie d.z d.y, d.z, d.V, d.O⟩ : Key) = ⟨tie d.z (tie c.z c.x), tie d.z .pawn, d.z, c.V, d.O⟩
      rw [y', eV, less_of (f.atY hy).2.2.1, tie_step x' hzz]
    · have e2 : d.pY = c.K := by simp [pY, y', eK]
      rw [e1, e2]; exact h
  · rename_i no'
    have y' : d.y = c.y := by
      rw [ey]; split
      · rename_i e; exact Classical.byContradiction fun hy => no' ⟨mt key_y.1 (Ne.symm hy), by rw [pY_of (Ne.symm hy), e]⟩
      · rfl
    refine ⟨d, c.key.lose t, on, fd, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · show (⟨tie d.z d.x, tie d.z d.y, d.z, d.V, d.O⟩ : Key) = ⟨tie d.z (tie c.z c.x), tie d.z (tie c.z c.y), d.z, less c.V t, d.O⟩
      rw [eV, tie_step x' hzz, tie_step y' hzz]
    · have e2 : d.pY = c.pY := by simp [pY, y', eY, eK]
      rw [e1, e2]; exact h

/-- No line comes back to its start. -/
theorem no_return {s : Square} : ¬ mem lines[s] s = true := by
  have h : ∀ s : Square, mem lines[s] s = false := by decide +kernel
  rw [h s]; simp

/-- Where nobody stands. -/
theorem empty_of_men (on : c.On b) {u : Square} (h : mem (menOf c.key c.K c.k c.pX c.pY) u = false) (ne : u ≠ c.q) : b[u] = none := by
  simp only [menOf, mem_or, Bool.or_eq_false_iff, mem_single, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have a5 : ¬ (c.x ≠ .pawn ∧ u = c.X) := by
    rintro ⟨hx, rfl⟩; rw [ite_eq_right (mt key_x.1 hx), pX_of hx] at h5; simp at h5
  have a6 : ¬ (c.y ≠ .pawn ∧ u = c.Y) := by
    rintro ⟨hy, rfl⟩; rw [ite_eq_right (mt key_y.1 hy), pY_of hy] at h6; simp at h6
  have a1 : mem c.V u = false := h1
  have a2 : mem c.O u = false := h2
  rw [on u, man, ite_eq_right (fun e => h3 e.symm), ite_eq_right (fun e => h4 e.symm), ite_eq_right a5, ite_eq_right a6, ite_eq_right (fun e => ne e.2), a1, a2]; simp

theorem sees_attacks {z : Kind} {o : Side} {occ : UInt64} {X : Square} (free : ∀ u, mem occ u = false → u ≠ X → b[u] = none) (h : mem (sees z occ t) X = true) : t ∈ b.attacks ⟨o, z⟩ X := by
  unfold sees at h
  split at h
  · rename_i e; subst e; exact rays_attacks free h
  · split at h
    · rename_i e; subst e; exact leap_symm (mem_leap.1 h)
    · simp at h

theorem leads_attacks {z : Kind} {o : Side} {occ g : UInt64} {X : Square} (free : ∀ u, mem occ u = false → u ≠ X → b[u] = none) (h : mem (leads z occ g) X = true) :
    ∃ t, mem g t = true ∧ t ≠ X ∧ t ∈ b.attacks ⟨o, z⟩ X := by
  unfold leads at h
  split at h
  · rename_i e; subst e
    obtain ⟨t, ht, a⟩ := slides_attacks free h
    exact ⟨t, ht, fun e => no_return (by rw [e] at a; exact lines_of_attacks a), a⟩
  · split at h
    · rename_i e; subst e
      obtain ⟨t, ht, a⟩ := mem_hop h
      exact ⟨t, ht, fun e => (by rw [e] at a; exact (by decide : ∀ X : Square, X ∉ leaps.filterMap X.step) _ a), a⟩
    · simp at h

theorem man_sees (on : c.On b) (h : mem (sees c.z (menOf c.key c.K c.k c.pX c.pY) t) c.q = true) : t ∈ b.attacks ⟨.black, c.z⟩ c.q :=
  sees_attacks (fun _ hu ne => empty_of_men on hu ne) h

/-- One of White's men, not his king. -/
theorem whites_man (on : c.On b) (f : c.Fits) (h : mem (whites c.key c.pX c.pY) t = true) : t ≠ c.K ∧ ∃ y, b[t] = some y ∧ y.side = .white := by
  simp only [whites, mem_or, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact ⟨fun e => absurd (show mem c.V c.K = true by rw [← e]; exact h) (by simp [f.atK.1]), _, on.V_ f h, rfl⟩
  · split at h
    · simp at h
    · rename_i hx; have hx := mt key_x.2 hx
      simp only [mem_single, decide_eq_true_eq, pX_of hx] at h; subst h
      exact ⟨(f.atX hx).1, _, on.X_ f hx, rfl⟩
  · split at h
    · simp at h
    · rename_i hy; have hy := mt key_y.2 hy
      simp only [mem_single, decide_eq_true_eq, pY_of hy] at h; subst h
      exact ⟨(f.atY hy).1, _, on.Y_ f hy, rfl⟩

/-- Where a man of White's stands, there is none of Black's. -/
theorem notBlack_of (on : c.On b) (f : c.Fits) {y : Man} (h : b[t] = some y) (side : y.side = .white) : c.NotBlack t := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; rw [on.k_ f] at h; cases h; cases side
  · cases o : mem c.O t with
    | false => rfl
    | true => rw [on.O_ f o] at h; cases h; cases side
  · rintro hz rfl; rw [on.q_ f hz] at h; cases h; cases side

/-- Black isn't in check where the tables say so. -/
theorem quiet_on (on : c.On b) (f : c.Fits) (hz : c.z ≠ .pawn) (far : mem near[c.K] c.k = false)
    (h : mem (quietQ c.key c.K c.k c.pX c.pY) c.q = true) : b.inCheck .black = false := by
  unfold quietQ at h
  split at h
  · simp at h
  rename_i pawns
  simp only [mem_and, Bool.and_eq_true] at h
  have hQb := on.q_ f hz
  refine on.safe f far (by have : ¬ mem (hitsW c.V) c.k = true := pawns; simpa using this) (fun hx a => ?_) (fun hy a => ?_)
  · obtain ⟨w, hwm, hfree⟩ := rides_of_attacks (full on f) (mt cov_pawn.1 hx) (mt cov_king.1 f.one.1) (attacks_cov a)
    have h1 := h.1
    rw [ite_eq_right (mt key_x.1 hx), pX_of hx] at h1
    have h2 := (mem_every h1).2 (c.k, w) (by rw [show c.key.x = cov c.x from tie_man hz]; exact hwm)
    have e : (w &&& (single c.K ||| if c.key.y = .pawn then 0 else single c.pY) == 0) = true := by
      rw [beq_iff_eq]; apply word_ext; intro u
      rw [mem_and, mem_zero, Bool.and_eq_false_iff]
      cases o : mem w u with
      | false => exact Or.inl rfl
      | true =>
        right
        have hu := hfree u o
        simp only [mem_or, Bool.or_eq_false_iff, mem_single, decide_eq_false_iff_not]
        refine ⟨fun e => (by rw [← e, on.K_] at hu; cases hu), ?_⟩
        split
        · simp
        · rename_i hy; have hy := mt key_y.2 hy
          simp only [mem_single, decide_eq_false_iff_not, pY_of hy]
          exact fun e => by rw [← e, on.Y_ f hy] at hu; cases hu
    simp only [decide_true, e, Bool.and_self, ite_true] at h2
    rw [hfree _ h2] at hQb; cases hQb
  · obtain ⟨w, hwm, hfree⟩ := rides_of_attacks (full on f) (mt cov_pawn.1 hy) (mt cov_king.1 f.one.2.1) (attacks_cov a)
    have h1 := h.2
    rw [ite_eq_right (mt key_y.1 hy), pY_of hy] at h1
    have h2 := (mem_every h1).2 (c.k, w) (by rw [show c.key.y = cov c.y from tie_man hz]; exact hwm)
    have e : (w &&& (single c.K ||| if c.key.x = .pawn then 0 else single c.pX) == 0) = true := by
      rw [beq_iff_eq]; apply word_ext; intro u
      rw [mem_and, mem_zero, Bool.and_eq_false_iff]
      cases o : mem w u with
      | false => exact Or.inl rfl
      | true =>
        right
        have hu := hfree u o
        simp only [mem_or, Bool.or_eq_false_iff, mem_single, decide_eq_false_iff_not]
        refine ⟨fun e => (by rw [← e, on.K_] at hu; cases hu), ?_⟩
        split
        · simp
        · rename_i hx; have hx := mt key_x.2 hx
          simp only [mem_single, decide_eq_false_iff_not, pX_of hx]
          exact fun e => by rw [← e, on.X_ f hx] at hu; cases hu
    simp only [decide_true, e, Bool.and_self, ite_true] at h2
    rw [hfree _ h2] at hQb; cases hQb

/-- With only White's king there is no check. -/
theorem quiet_bare (on : c.On b) (f : c.Fits) (far : mem near[c.K] c.k = false) (h : c.key.bare = true) : b.inCheck .black = false := by
  obtain ⟨h1, h2, h3⟩ := bare_iff.1 h
  refine on.safe f far ?_ (fun hx => absurd (key_x.1 h1) hx) (fun hy => absurd (key_y.1 h2) hy)
  have h3 : c.V = 0 := h3
  cases o : mem (hitsW c.V) c.k with
  | false => rfl
  | true => obtain ⟨s, hs, _⟩ := mem_hitsW.1 o; rw [h3] at hs; simp at hs

/-- Black has no man, and he isn't in check where the tables say so. -/
theorem quiet_solo (on : c.On b) (f : c.Fits) (hz : c.z = .pawn) (hy : c.y = .pawn) (far : mem near[c.K] c.k = false) (h : mem (quietA c.key c.K c.k) c.pX = true) : b.inCheck .black = false := by
  unfold quietA at h
  split at h
  · simp at h
  rename_i pawns
  refine on.safe f far (by have : ¬ mem (hitsW c.V) c.k = true := pawns; simpa using this) (fun hx a => ?_) (fun hy' => absurd hy hy')
  rw [ite_eq_right (mt key_x.1 hx), pX_of hx] at h
  have := goes_of_attacks hx f.one.1 (occ := c.key.V ||| c.key.O ||| single c.K) (g := single c.k) (t := c.k) (X := c.X) (b := b) (o := .white) (by
    intro u hu
    rw [mem_or, Bool.or_eq_true, mem_single, decide_eq_true_eq] at hu
    rcases hu with hu | rfl
    · exact full on f u hu
    · rw [on.K_]; simp) (by
    obtain ⟨h1, h2, h3, h4⟩ := f.atX hx
    have h3 : mem c.key.V c.X = false := h3
    have h4 : mem c.key.O c.X = false := h4
    simp [h3, h4, Ne.symm h1]) (by simp) a
  rw [mem_not, show c.key.x = c.x from tie_none hz, this] at h; cases h

/-- Black has moved, and the tables claim that he holds. -/
theorem calm_of (hC : C.Keeps) (on : c.On b) (f : c.Fits) (far : mem near[c.K] c.k = false) (h : c.key.bare = false → C.W c = true) : b.inCheck .black = false ∧ C.Calm ⟨b, .white, none⟩ := by
  cases bare : c.key.bare with
  | true => exact ⟨quiet_bare on f far bare, rfl, rfl, quiet_bare on f far bare, c, on, f, Or.inl bare⟩
  | false =>
    have h := h bare
    have quiet : b.inCheck .black = false := by
      by_cases hz : c.z = .pawn
      · rw [W_none hz, Bool.and_eq_true, decide_eq_true_eq] at h
        exact quiet_solo on f hz (key_y.1 h.1) far (hC.whiteA hz h.1 bare h.2).1
      · rw [W_man hz] at h
        exact quiet_on on f hz far (hC.whiteQ hz bare h).1
    exact ⟨quiet, rfl, rfl, quiet, c, on, f, Or.inr h⟩

theorem lost_imp {m : Key} (g : m.Good) {K X Y : Square} {P P' : Key → Square → Square → Prop} (h : lost m K X Y t P)
    (imp : ∀ m' X Y, m'.z = m.z → m'.O = m.O → m'.Good → P m' X Y → P' m' X Y) : lost m K X Y t P' := by
  have p : ∀ z, tie z .pawn = .pawn := fun z => tie_pawn.2 rfl
  unfold lost at *; split
  · rename_i hh; rw [ite_eq_left hh] at h; exact imp _ _ _ rfl rfl ⟨g.2, p _⟩ h
  · rename_i hh; rw [ite_eq_right hh] at h; split
    · rename_i hh; rw [ite_eq_left hh] at h; exact imp _ _ _ rfl rfl ⟨g.1, p _⟩ h
    · rename_i hh; rw [ite_eq_right hh] at h; exact imp _ _ _ rfl rfl g h

theorem key_same {m : Key} {z : Kind} {O : UInt64} (g : m.Good) (h1 : m.z = z) (h2 : m.O = O) : { m.fit z with O := O } = m := by
  obtain ⟨x, y, z', V, O'⟩ := m
  subst h1 h2; obtain ⟨g1, g2⟩ := g
  have g1 : tie z' x = x := g1
  have g2 : tie z' y = y := g2
  show (⟨tie z' x, tie z' y, z', V, O'⟩ : Key) = ⟨x, y, z', V, O'⟩
  rw [g1, g2]

theorem lost_mem {m : Key} {K X Y q : Square} {g : Key → Square → Square → UInt64} (h : mem (lost m K X Y t g) q = true) :
    lost m K X Y t fun m X Y => mem (g m X Y) q = true := by
  unfold lost at *; split
  · rename_i hh; rw [ite_eq_left hh] at h; exact h
  · rename_i hh; rw [ite_eq_right hh] at h; split
    · rename_i hh; rw [ite_eq_left hh] at h; exact h
    · rename_i hh; rw [ite_eq_right hh] at h; exact h

/-- Black has gone to `t`, and the tables claim that he holds, or White has only his king left. `d` is the scene then, before White's men are renamed. -/
theorem calm_left (hC : C.Keeps) {d : Scene} {b' : Board} (on : d.On b') (fd : d.Fits) (f : c.Fits) (hzz : d.z = .pawn → c.z = .pawn) (eK : d.K = c.K) (eV : d.V = less c.V t)
    (ex : d.x = if c.X = t then .pawn else c.x) (ey : d.y = if c.Y = t then .pawn else c.y) (eX : d.X = c.X) (eY : d.Y = c.Y)
    (far : mem near[c.K] d.k = false) (h : lost c.key c.K c.pX c.pY t fun m X Y => m.bare = false → C.w { m.fit d.z with O := d.O } c.K d.k X Y d.q = true) :
    b'.inCheck .black = false ∧ C.Calm ⟨b', .white, none⟩ := by
  obtain ⟨d', m, on2, f2, e1, e2, e3, e4, _, e6, h2⟩ := lost_spec on fd f hzz eK eV ex ey eX eY h
  refine calm_of hC on2 f2 (by simpa only [e3, e4, eK] using far) fun bare => ?_
  have bare : m.bare = false := by
    rw [e6] at bare; rw [← Bool.not_eq_true, bare_iff] at bare ⊢
    exact fun hh => bare ⟨tie_pawn.2 hh.1, tie_pawn.2 hh.2.1, hh.2.2⟩
  rw [Claims.W, e6, e2, e3, e4, eK]; exact h2 bare

theorem calm_lost (hC : C.Keeps) {d : Scene} {b' : Board} (on : d.On b') (fd : d.Fits) (f : c.Fits) (hzz : d.z = .pawn → c.z = .pawn) (eK : d.K = c.K) (eV : d.V = less c.V t)
    (ex : d.x = if c.X = t then .pawn else c.x) (ey : d.y = if c.Y = t then .pawn else c.y) (eX : d.X = c.X) (eY : d.Y = c.Y)
    (far : mem near[c.K] d.k = false) (h : lost c.key c.K c.pX c.pY t fun m X Y => C.w { m.fit d.z with O := d.O } c.K d.k X Y d.q = true) :
    b'.inCheck .black = false ∧ C.Calm ⟨b', .white, none⟩ :=
  calm_left hC on fd f hzz eK eV ex ey eX eY far (lost_imp key_good h fun _ _ _ _ _ _ h _ => h)

/-- Black's man is still there. -/
theorem lost_man (hz : c.z ≠ .pawn) {k q : Square} (h : mem (lost c.key c.K c.pX c.pY t fun m X Y => C.qw m c.K k X Y) q = true) :
    lost c.key c.K c.pX c.pY t fun m X Y => C.w { m.fit c.z with O := c.O } c.K k X Y q = true := by
  refine lost_imp key_good (lost_mem h) fun m X Y e1 e2 g h => ?_
  rw [show ({ m.fit c.z with O := c.O } : Key) = m from key_same g e1 e2, w_man (by rw [e1]; exact hz)]; exact h

theorem w_push (hz : c.z ≠ .pawn) {m : Key} {X Y q : Square} (g : m.Good) (e1 : m.z = c.key.z) (e2 : m.O = c.key.O) (h : mem (C.qw (m.push s t) c.K c.k X Y) q = true) :
    C.w { m.fit c.z with O := less c.O s ||| single t } c.K c.k X Y q = true := by
  have e : ({ m.fit c.z with O := less c.O s ||| single t } : Key) = m.push s t := by
    have e : ({ m.fit c.z with O := c.O } : Key) = m := key_same g e1 e2
    exact congrArg (fun m : Key => m.push s t) e
  have n : (m.push s t).z ≠ .pawn := fun e' => hz (e1.symm.trans e')
  rw [e, w_man n]; exact h

/-- What stands on an empty square of the scene, and what that means. -/
theorem free_of_empty (on : c.On b) (f : c.Fits) (e : b[t] = none) : t ≠ c.K ∧ mem c.V t = false ∧ (c.x ≠ .pawn → t ≠ c.X) ∧ (c.y ≠ .pawn → t ≠ c.Y) ∧ c.NotBlack t := by
  refine ⟨fun e' => (by rw [e', on.K_] at e; cases e), ?_, fun hx e' => (by rw [e', on.X_ f hx] at e; cases e), fun hy e' => (by rw [e', on.Y_ f hy] at e; cases e),
    fun e' => (by rw [e', on.k_ f] at e; cases e), ?_, fun hz e' => (by rw [e', on.q_ f hz] at e; cases e)⟩
  · cases o : mem c.V t with
    | false => rfl
    | true => rw [on.V_ f o] at e; cases e
  · cases o : mem c.O t with
    | false => rfl
    | true => rw [on.O_ f o] at e; cases e

/-- A step to a free square takes nothing. -/
theorem calm_step (hC : C.Keeps) {d : Scene} {b' : Board} (on : c.On b) (f : c.Fits) (e : b[t] = none) (on' : d.On b') (fd : d.Fits) (hzz : d.z = .pawn → c.z = .pawn) (eK : d.K = c.K) (eV : d.V = less c.V t)
    (ex : d.x = if c.X = t then .pawn else c.x) (ey : d.y = if c.Y = t then .pawn else c.y) (eX : d.X = c.X) (eY : d.Y = c.Y)
    (far : mem near[c.K] d.k = false) (h : C.w { c.key.fit d.z with O := d.O } c.K d.k c.pX c.pY d.q = true) : b'.inCheck .black = false ∧ C.Calm ⟨b', .white, none⟩ := by
  obtain ⟨_, nV, nX, nY, _⟩ := free_of_empty on f e
  refine calm_lost hC on' fd f hzz eK eV ex ey eX eY far ?_
  unfold lost
  rw [ite_eq_right fun hh => nX (mt key_x.2 hh.1) (by rw [hh.2, pX_of (mt key_x.2 hh.1)]), ite_eq_right fun hh => nY (mt key_y.2 hh.1) (by rw [hh.2, pY_of (mt key_y.2 hh.1)])]
  have : c.key.lose t = c.key := by
    show (⟨_, _, _, less c.V t, _⟩ : Key) = _
    rw [less_of nV]; rfl
  rw [this]; exact h

/-- Black has a queen, and one of his pawns moves. -/
theorem man_push (hC : C.Keeps) (on : c.On b) (f : c.Fits) (hz : c.z ≠ .pawn) (far : mem near[c.K] c.k = false) (hs : mem c.O s = true)
    (h : mem (pushQ C c.key c.K c.k c.pX c.pY (menOf c.key c.K c.k c.pX c.pY) s) c.q = true) {j : Option Square} : ∃ q ∈ (⟨b, .black, j⟩ : Position).moves, C.Calm q := by
  have hr : ∀ {x : UInt64} {o : Option Square} {g : Square → UInt64}, mem (match o with | none => 0 | some t => g t) c.q = true → ∃ t, o = some t ∧ mem (g t) c.q = true := by
    intro x o g h; cases o with
    | none => simp at h
    | some t => exact ⟨t, rfl, h⟩
  unfold pushQ at h
  rw [mem_or, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨t, st, h⟩ := hr (x := 0) h
    split at h
    · simp at h
    rename_i n1; simp only [Bool.not_eq_true] at n1
    rw [mem_or, Bool.or_eq_true] at h
    have n7 : t.rank ≠ 7 := by
      rw [step_iff] at st; have := s.isLt; have := rank_lt s; omega
    rcases h with h | h
    · rw [mem_less] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
      have e := empty_of_men on n1 h.2
      obtain ⟨nK, nV, nX, nY, free⟩ := free_of_empty on f e
      obtain ⟨on', f'⟩ := pawnB_on on f hs nK free
      obtain ⟨legal, hc⟩ := calm_step hC on f e on' f' id rfl rfl rfl rfl rfl rfl far (w_push hz key_good rfl rfl h.1)
      exact ⟨_, pawn_step on f hs st (by rw [← on t]; exact e) (down_foot n7) legal, hc⟩
    · split at h
      · rename_i hh
        obtain ⟨u, su, h⟩ := hr (x := 0) h
        split at h
        · simp at h
        rename_i n2
        simp only [mem_less, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
        have e1 := empty_of_men on n1 h.1.2
        have e := empty_of_men on (by simpa using n2) h.2
        obtain ⟨nK, nV, nX, nY, free⟩ := free_of_empty on f e
        obtain ⟨on', f'⟩ := pawnB_on on f hs nK free
        rw [foot_pawn (show u.rank ≠ 0 by have := (step_iff.1 su).2; have := hh.1; simp only at *; omega)] at on'
        obtain ⟨legal, hc⟩ := calm_step hC on f e on' f' id rfl rfl rfl rfl rfl rfl far (w_push hz key_good rfl rfl h.1.1)
        exact ⟨_, pawn_double on f hs hh.1 st (by rw [← on t]; exact e1) su (by rw [← on u]; exact e) hh.2 legal, hc⟩
      · simp at h
  · obtain ⟨t, ht, h⟩ := mem_gather.1 h
    split at h
    · rename_i hh
      obtain ⟨nK, y, hy, side⟩ := whites_man on f hh
      have free := notBlack_of on f hy side
      obtain ⟨on', f'⟩ := pawnB_on on f hs nK free
      obtain ⟨legal, hc⟩ := calm_lost hC on' f' f id rfl rfl rfl rfl rfl rfl far (lost_imp key_good (lost_mem h) fun m X Y e1 e2 g h => w_push hz g e1 e2 h)
      have n7 : t.rank ≠ 7 := by
        obtain ⟨⟨x, z⟩, hd, st⟩ := List.mem_filterMap.1 ht
        rw [step_iff] at st; have := rank_lt s
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hd
        omega
      exact ⟨_, pawn_takes on f hs ht ⟨y, hy, side⟩ (down_foot n7) legal, hc⟩
    · simp at h

/-- Black's king moves. -/
theorem king_ok (hC : C.Keeps) (on : c.On b) (f : c.Fits) (hz : c.z ≠ .pawn) (ht : t ∈ around.filterMap c.k.step) (h : mem (kingQ C c.key c.K c.pX c.pY t) c.q = true) {j : Option Square} :
    ∃ q ∈ (⟨b, .black, j⟩ : Position).moves, C.Calm q := by
  unfold kingQ at h
  split at h
  · simp at h
  rename_i no; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at no
  obtain ⟨⟨n1, n2⟩, n3⟩ := no
  simp only [mem_less, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  have free : c.NotBlack t := ⟨near_ne ht, n1, fun _ => h.2⟩
  obtain ⟨on', f'⟩ := kingB_on on f n3 free
  obtain ⟨legal, hc⟩ := calm_lost hC on' f' f id rfl rfl rfl rfl rfl rfl n2 (lost_man hz h.1)
  exact ⟨_, king_move on f ht free legal, hc⟩

/-- Black's man takes one of White's. -/
theorem take_ok (hC : C.Keeps) (on : c.On b) (f : c.Fits) (hz : c.z ≠ .pawn) (far : mem near[c.K] c.k = false) (ht : mem (whites c.key c.pX c.pY) t = true)
    (h : mem (takeQ C c.key c.K c.k c.pX c.pY (menOf c.key c.K c.k c.pX c.pY) t) c.q = true) {j : Option Square} : ∃ q ∈ (⟨b, .black, j⟩ : Position).moves, C.Calm q := by
  unfold takeQ at h
  split at h
  · rename_i hh
    obtain ⟨nK, y, hy, side⟩ := whites_man on f ht
    have free := notBlack_of on f hy side
    obtain ⟨on', f'⟩ := manB_on on f hz nK free
    obtain ⟨legal, hc⟩ := calm_lost hC on' f' f id rfl rfl rfl rfl rfl rfl far (lost_man hz hh)
    exact ⟨_, man_move on f hz (man_sees on h) free legal, hc⟩
  · simp at h

theorem far_of (on : c.On b) (f : c.Fits) (calm : b.inCheck .white = false) : mem near[c.K] c.k = false := by
  cases o : mem near[c.K] c.k with
  | false => rfl
  | true => rw [on.check_king f o] at calm; cases calm

/-- White has just made a new man. Black takes one of White's two men, or the tables claim that he holds. -/
theorem answer (hC : C.Keeps) (on : c.On b) (f : c.Fits) (hz : c.z ≠ .pawn) (hx : c.x ≠ .pawn) (hy : c.y ≠ .pawn) (calm : b.inCheck .white = false)
    (h : mem (answers C c.key c.K c.k c.pX c.pY) c.q = true) {j : Option Square} : C.B c = true ∨ ∃ q ∈ (⟨b, .black, j⟩ : Position).moves, C.Calm q := by
  have two : ∀ t ∈ [c.pX, c.pY], mem (whites c.key c.pX c.pY) t = true := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    simp only [whites, ite_eq_right (mt key_x.1 hx), ite_eq_right (mt key_y.1 hy), mem_or, mem_single, Bool.or_eq_true, decide_eq_true_eq]
    rcases ht with rfl | rfl <;> simp
  unfold answers at h
  simp only [mem_or, Bool.or_eq_true, mem_gather] at h
  rcases h with ((h | ⟨t, ht, h⟩) | ⟨t, ht, h⟩) | h
  · rw [on.check_man f hz (man_sees on h)] at calm; cases calm
  · split at h
    · rename_i n; exact Or.inr (king_ok hC on f hz (mem_near.1 n) h)
    · simp at h
  · exact Or.inr (take_ok hC on f hz (far_of on f calm) (two t ht) h)
  · left; rw [B_man hz]; exact h

/-- The same if it is White's only man. -/
theorem answer_one (hC : C.Keeps) (on : c.On b) (f : c.Fits) (hz : c.z ≠ .pawn) (hx : c.x ≠ .pawn) (hy : c.y = .pawn) (calm : b.inCheck .white = false)
    (h : mem (answers C c.key c.K c.k c.pX c.pY) c.q = true) {j : Option Square} : C.B c = true ∨ ∃ q ∈ (⟨b, .black, j⟩ : Position).moves, C.Calm q := by
  have one : ∀ t ∈ [c.pX, c.pY], t = c.K ∨ mem (whites c.key c.pX c.pY) t = true := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · right; simp only [whites, ite_eq_right (mt key_x.1 hx), mem_or, mem_single]; simp
    · exact Or.inl (by simp [pY, hy])
  unfold answers at h
  simp only [mem_or, Bool.or_eq_true, mem_gather] at h
  rcases h with ((h | ⟨t, ht, h⟩) | ⟨t, ht, h⟩) | h
  · rw [on.check_man f hz (man_sees on h)] at calm; cases calm
  · split at h
    · rename_i n; exact Or.inr (king_ok hC on f hz (mem_near.1 n) h)
    · simp at h
  · rcases one t ht with rfl | two
    · unfold takeQ at h
      split at h
      · rw [on.check_man f hz (man_sees on h)] at calm; cases calm
      · simp at h
    · exact Or.inr (take_ok hC on f hz (far_of on f calm) two h)
  · left; rw [B_man hz]; exact h

/-- A queen who has stayed on `v` attacks `t`. -/
theorem past_attacks (on : c.On b) {v : Square} (h : mem (past (menOf c.key c.K c.k c.pX c.pY) v t) c.q = true) : t ∈ b.attacks ⟨.black, .queen⟩ v := by
  obtain ⟨⟨t', w⟩, he, hq⟩ := mem_gather.1 h
  clear h
  split at hq
  · rename_i hh
    obtain ⟨e, free⟩ := hh
    have e : t' = t := e
    have free : w &&& menOf c.key c.K c.k c.pX c.pY = 0 := free
    have hq : mem (~~~w) c.q = true := hq
    subst e
    rw [mem_not, Bool.not_eq_true'] at hq
    refine attacks_of_rides he fun u hu => empty_of_men on ?_ fun e => ?_
    · have := congrArg (mem · u) free
      simp only [mem_and, mem_zero, hu, Bool.true_and] at this
      exact this
    · rw [← e, hu] at hq; cases hq
  · simp at hq

/-- That queen takes the last man that White has besides his king. -/
theorem stay_takes (on : c.On b) (f : c.Fits) (far : mem near[c.K] c.k = false) {v : Square} (hv : mem c.O v = true) (r : v.rank = 0) (ht : mem (whites c.key c.pX c.pY) t = true)
    (last : less (whites c.key c.pX c.pY) t = 0) (a : t ∈ b.attacks ⟨.black, .queen⟩ v) {j : Option Square} : ∃ q ∈ (⟨b, .black, j⟩ : Position).moves, ¬ Wins .white q := by
  obtain ⟨nK, y, hy, side⟩ := whites_man on f ht
  have hQ : b[v] = some ⟨.black, .queen⟩ := by rw [on.O_ f hv, foot_queen r]
  have only : ∀ u, mem (whites c.key c.pX c.pY) u = true → u = t := fun u hu => by
    have := congrArg (mem · u) last
    simp only [mem_less, mem_zero, hu, Bool.true_and, Bool.not_eq_false', decide_eq_true_eq] at this
    exact this.symm
  have bare : (go b v t ⟨.black, .queen⟩).bare .white = true := by
    refine Board.bare_iff.2 fun u m e side => ?_
    rw [get_go] at e
    split at e
    · cases e; cases side
    split at e
    · cases e
    rename_i ne _
    rcases on.white e side with ⟨_, rfl⟩ | ⟨hx, e, _⟩ | ⟨hy, e, _⟩ | ⟨hV, _⟩
    · rfl
    · refine absurd (only u ?_).symm ne
      simp only [whites, mem_or, ite_eq_right (mt key_x.1 hx), pX_of hx, mem_single, e]; simp
    · refine absurd (only u ?_).symm ne
      simp only [whites, mem_or, ite_eq_right (mt key_y.1 hy), pY_of hy, mem_single, e]; simp
    · refine absurd (only u ?_).symm ne
      have hV : mem c.key.V u = true := hV
      simp only [whites, mem_or, hV]; simp
  refine ⟨_, piece_black hQ rfl (by decide) a (on.notBlack (notBlack_of on f hy side)) ?_, bare_never_wins bare (Or.inl rfl)⟩
  cases e : (go b v t ⟨.black, .queen⟩).inCheck .black with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨u, hu, a⟩ := inCheck_iff.1 e
    obtain ⟨s, m, hs, side, a⟩ := attacked_iff.1 a
    have km := Board.bare_iff.1 bare s m hs side
    obtain ⟨side', kind⟩ := m
    have side : side' = .white := side
    have km : kind = .king := km
    subst side km
    have back : ∀ {w : Square} {x : Side}, (go b v t ⟨.black, .queen⟩)[w] = some ⟨x, .king⟩ → b[w] = some ⟨x, .king⟩ := fun {w x} h => by
      rw [get_go] at h
      split at h
      · cases h
      split at h
      · cases h
      · exact h
    have sK : s = c.K := by
      rcases on.white (back hs) rfl with ⟨e, _⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩
      · exact e
      · exact absurd (congrArg Man.kind e).symm f.one.1
      · exact absurd (congrArg Man.kind e).symm f.one.2.1
      · cases e
    have uk : u = c.k := by
      rcases on.black (back hu) rfl with ⟨e, _⟩ | ⟨_, _, e⟩ | ⟨_, e⟩
      · exact e
      · exact absurd (congrArg Man.kind e).symm f.one.2.2
      · exact absurd (congrArg Man.kind e).symm foot_king
    subst sK uk
    rw [mem_near.2 a] at far; cases far

/-- Black has a queen, and the tables claim that he holds. Then he has a move to a scene that they claim as well, or one after which White has nothing left to win with. -/
theorem black_man (hC : C.Keeps) (on : c.On b) (f : c.Fits) (hz : c.z ≠ .pawn) (bare : c.key.bare = false) (h : C.B c = true) (calm : b.inCheck .white = false) {j : Option Square} :
    ∃ q ∈ (⟨b, .black, j⟩ : Position).moves, C.Calm q ∨ ¬ Wins .white q := by
  have far := far_of on f calm
  have done : (∃ q ∈ (⟨b, .black, j⟩ : Position).moves, C.Calm q) → ∃ q ∈ (⟨b, .black, j⟩ : Position).moves, C.Calm q ∨ ¬ Wins .white q := fun ⟨q, hq, h⟩ => ⟨q, hq, Or.inl h⟩
  have h : mem (C.qb c.key c.K c.k c.pX c.pY) c.q = true := by rw [B_man hz] at h; exact h
  have h := hC.blackQ hz bare (f.atq hz).2.1 h
  unfold blackQ at h
  split at h
  · rename_i o; rw [on.check_pawn f o] at calm; cases calm
  simp only [mem_or, Bool.or_eq_true, mem_gather] at h
  rcases h with ((((h | ⟨t, ht, h⟩) | h) | ⟨t, ht, h⟩) | ⟨s, hs, h⟩) | h
  · rw [on.check_man f hz (man_sees on h)] at calm; cases calm
  · exact done (king_ok hC on f hz (by rw [get_nbrs] at ht; exact ht) h)
  · refine done ?_
    obtain ⟨t, ht, ne, a⟩ := leads_attacks (b := b) (o := .black) (X := c.q) (fun u hu ne => empty_of_men on hu ne) h
    simp only [mem_and, mem_not, Bool.and_eq_true, Bool.not_eq_true'] at ht
    have e := empty_of_men on ht.2 ne
    have nO : mem c.O t = false := by
      cases o : mem c.O t with
      | false => rfl
      | true => rw [on.O_ f o] at e; cases e
    have free : c.NotBlack t := ⟨fun e' => (by rw [e', on.k_ f] at e; cases e), nO, fun _ => ne⟩
    have nK : t ≠ c.K := fun e' => by rw [e', on.K_] at e; cases e
    have nV : mem c.V t = false := by
      cases o : mem c.V t with
      | false => rfl
      | true => rw [on.V_ f o] at e; cases e
    obtain ⟨on', f'⟩ := manB_on on f hz nK free
    have ex : (c.manB t).x = c.x := by
      show (if c.X = t then _ else _) = _
      split
      · rename_i e'; exact Classical.byContradiction fun hx => by rw [← e', on.X_ f (Ne.symm hx)] at e; cases e
      · rfl
    have ey : (c.manB t).y = c.y := by
      show (if c.Y = t then _ else _) = _
      split
      · rename_i e'; exact Classical.byContradiction fun hx => by rw [← e', on.Y_ f (Ne.symm hx)] at e; cases e
      · rfl
    have ek : (c.manB t).key = c.key := by
      show (⟨tie c.z _, tie c.z _, c.z, less c.V t, c.O⟩ : Key) = _
      rw [ex, ey, less_of nV]; rfl
    have e1 : (c.manB t).pX = c.pX := by unfold pX; rw [ex]; rfl
    have e2 : (c.manB t).pY = c.pY := by unfold pY; rw [ey]; rfl
    obtain ⟨legal, hc⟩ := calm_of hC on' f' far (fun _ => by rw [W_man (show (c.manB t).z ≠ .pawn from hz), ek, e1, e2]; exact ht.1)
    exact ⟨_, man_move on f hz a free legal, hc⟩
  · exact done (take_ok hC on f hz far (mem_squares.1 ht) h)
  · exact done (man_push hC on f hz far (mem_squares.1 hs) h)
  · unfold stays at h
    split at h
    · simp at h
    obtain ⟨v, hv, h⟩ := mem_gather.1 h
    obtain ⟨hv, r⟩ := mem_stay (mem_squares.1 hv)
    rw [mem_or, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [on.check_stay f hv r (past_attacks on h)] at calm; cases calm
    · obtain ⟨t, ht, h⟩ := mem_gather.1 h
      split at h
      · rename_i last
        obtain ⟨q, hq, h⟩ := stay_takes on f far hv r (mem_squares.1 ht) last (past_attacks on h) (j := j)
        exact ⟨q, hq, Or.inr h⟩
      · simp at h

end

end Solve
