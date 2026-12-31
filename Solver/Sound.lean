import Solver.Black

/-!
# What the solver finds is true

`solveOne_true`: if the memo is true, what `solveOne` adds is true as well. The loops start with what is won because of the ways out,
and every round only adds positions from which one side or the other gets to what was won before. A round costs two half-moves, and there are
49 rounds at most, so the clock never reaches 100.
-/

namespace Solve

open Men

variable {memo : Memo} {m : Men} {K k X t : Square} {n c : Nat}

/-- Round `n`: these are won even if the clock has already run for a while. -/
def OkW (m : Men) (n : Nat) (w : Words) : Prop := ∀ K k X c, c + 2 * n ≤ 99 → mem w[idx K k] X = true → WinW m K k X c
def OkB (m : Men) (n : Nat) (b : Words) : Prop := ∀ K k X c, c + 2 * n ≤ 98 → mem b[idx K k] X = true → WinB m K k X c

theorem OkW.next {w : Words} (h : OkW m n w) : OkW m (n + 1) w := fun K k X c hc hx => h K k X c (by omega) hx
theorem OkB.next {b : Words} (h : OkB m n b) : OkB m (n + 1) b := fun K k X c hc hx => h K k X c (by omega) hx

theorem idx_inj {K k K' k' : Square} : idx K k = idx K' k' ↔ K = K' ∧ k = k' := by
  constructor
  · intro h; have a := congrArg kingW h; have b := congrArg kingB h; simp only [kingW_idx, kingB_idx] at a b; exact ⟨a, b⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem get_setW (v : Words) (i j : Pair) (x : UInt64) : (v.set i x)[j] = if i = j then x else v[j] := by
  simp only [Fin.getElem_fin, Vector.getElem_set, Fin.ext_iff]

/-- A property of words that holds for each bit on its own. -/
def Each (P : Square → Square → Square → Prop) (v : Words) : Prop := ∀ K k X, mem v[idx K k] X = true → P K k X

theorem each_none {P : Square → Square → Square → Prop} : Each P noWords := by
  intro K k X h; simp only [noWords, Fin.getElem_fin, Vector.getElem_replicate, mem_zero] at h; cases h

/-- Adding true bits keeps everything true. -/
theorem add_each {P : Square → Square → Square → Prop} {s : Known} {x : UInt64} (h1 : Each P s.now) (h2 : Each P s.new) (hx : ∀ X, mem x X = true → P K k X) :
    Each P (s.add K k x).now ∧ Each P (s.add K k x).new := by
  obtain ⟨now, new, rows⟩ := s
  simp only [Known.add]
  split
  · exact ⟨h1, h2⟩
  · constructor
    · intro K' k' X hX
      simp only [get_setW] at hX
      split at hX
      · rename_i e; obtain ⟨rfl, rfl⟩ := idx_inj.1 e
        simp only [mem_or, mem_and, Bool.or_eq_true, Bool.and_eq_true] at hX
        exact hX.elim (h1 _ _ _) fun h => hx X h.1
      · exact h1 _ _ _ hX
    · intro K' k' X hX
      simp only [get_setW] at hX
      split at hX
      · rename_i e; obtain ⟨rfl, rfl⟩ := idx_inj.1 e
        simp only [mem_and, Bool.and_eq_true] at hX
        exact hx X hX.1
      · exact h2 _ _ _ hX

theorem eachBit_inv {σ : Type} {P : σ → Prop} {f : Square → σ → σ} (h : ∀ t (r : σ), P r → P (f t r)) : ∀ n x (s : σ), P s → P (eachBit f n x s)
  | 0, _, _, hs => hs
  | n + 1, x, _, hs => by
    rw [eachBit]; split
    · exact hs
    · exact eachBit_inv h n _ _ (h _ _ hs)

theorem foldl_inv {α σ : Type} {P : σ → Prop} {f : σ → α → σ} : ∀ (l : List α) (s : σ), (∀ s, ∀ a ∈ l, P s → P (f s a)) → P s → P (l.foldl f s)
  | [], _, _, hs => hs
  | a :: l, s, h, hs => foldl_inv l _ (fun s b hb => h s b (List.mem_cons_of_mem _ hb)) (h s a (List.mem_cons_self ..) hs)

theorem eachPair_inv {σ : Type} {P : σ → Prop} {f : Square → Square → σ → σ} (h : ∀ K k r, P r → P (f K k r)) (rows : Rows) {s : σ} (hs : P s) : P (eachPair f rows s) :=
  foldl_inv _ _ (fun _ K _ hs => eachBit_inv (h K) 64 _ _ hs) hs

/-! ## One look at a pair of king squares -/

/-- What is known in round `n`: `now` and `new`, for all clocks. -/
def KnownW (m : Men) (n : Nat) (s : Known) : Prop := ∀ c, c + 2 * n ≤ 99 → Each (fun K k X => WinW m K k X c) s.now ∧ Each (fun K k X => WinW m K k X c) s.new
def KnownB (m : Men) (n : Nat) (s : Known) : Prop := ∀ c, c + 2 * n ≤ 98 → Each (fun K k X => WinB m K k X c) s.now ∧ Each (fun K k X => WinB m K k X c) s.new

theorem mem_taken {x : UInt64} (h : mem (taken x K t) X = true) : mem x X = true ∨ (X = t ∧ mem x K = true) := by
  simp only [taken, mem_ite, mem_or, mem_single] at h; grind

theorem mem_kingsB {S : Setting} {w : Words} {bad : UInt64} : ∀ {l : List Square} {acc : UInt64}, mem (kingsB S w K bad l acc) X = true →
    mem acc X = true ∧ ∀ t ∈ l, mem bad t = false → mem (taken w[idx K t] K t) X = true ∨ mem (hitAt S.queen S.hit K t) X = true
  | [], acc, h => ⟨h, by simp⟩
  | a :: l, acc, h => by
    rw [kingsB] at h
    split at h
    · simp at h
    · obtain ⟨h1, h2⟩ := mem_kingsB h
      by_cases ha : mem bad a = true
      · rw [ite_eq_left ha] at h1
        refine ⟨h1, fun t ht => ?_⟩
        rcases List.mem_cons.1 ht with rfl | ht
        · intro h; rw [ha] at h; cases h
        · exact h2 t ht
      · rw [ite_eq_right ha] at h1
        simp only [mem_and, mem_or, Bool.and_eq_true, Bool.or_eq_true] at h1
        refine ⟨h1.1, fun t ht => ?_⟩
        rcases List.mem_cons.1 ht with rfl | ht
        · intro _; exact h1.2
        · exact h2 t ht

theorem hit_setting {posts : List Square} (q : m.queen = true) (K t : Square) : (setting memo posts m).hit[idx K t] = hitsOf true m.occ K t := by
  simp only [setting, q, ite_true, hitWords, get_ofFn, kingW_idx, kingB_idx]

theorem lookB_ok (T : memo.True) (ap : m.Apart) {posts : List Square} {w : Words} (hw : OkW m n w) (K k : Square) (s : Known) (h : KnownB m n s) :
    KnownB m n (lookB (setting memo posts m) w K k s) := by
  intro c hc
  simp only [lookB]
  split
  · exact h c hc
  refine add_each (h c hc).1 (h c hc).2 fun X hX => ?_
  obtain ⟨h1, h2⟩ := mem_kingsB hX
  simp only [mem_and, Bool.and_eq_true] at h1
  have hh : m.queen = true → ∀ K t, (setting memo posts m).hit[idx K t] = hitsOf true m.occ K t := fun q K t => hit_setting q K t
  refine outB_win T ap (by omega) hh h1.1 fun t nr tK occ g far no => ?_
  have a := h2 t (by rw [get_nbrs]; exact nr) (by
    show mem ((m.occ ||| guard m) ||| near[K]) t = false
    have nk : mem near[K] t = false := by
      cases e : mem near[K] t with
      | false => rfl
      | true => exact absurd (mem_near.1 e) far
    rw [mem_or, mem_or, occ, g, nk]; rfl)
  rw [show (setting memo posts m).queen = m.queen from rfl, hitAt_eq hh, no] at a
  rcases mem_taken (a.resolve_right (by simp)) with a | ⟨rfl, a⟩
  · have w1 := hw K t X (c + 1) (by omega) a
    exact ⟨fun _ => w1, fun e => absurd e.symm w1.1.other⟩
  · exact ⟨fun ne => absurd rfl ne, fun _ => hw K X K 0 (by omega) a⟩

theorem comes_attacks {S : Setting} {x : UInt64} (hq : S.queen = m.queen) (hm : S.men = m.occ) (h : mem (comes S K k x) X = true) :
    ∃ Y, mem x Y = true ∧ Y ∈ (m.board K k X).attacks m.third X := by
  unfold comes at h; rw [hq] at h
  cases q : m.queen with
  | true =>
    simp only [q, ite_true] at h
    rw [show m.third = ⟨.white, .queen⟩ by simp [third, q]]
    refine slides_attacks (fun u hu ne => ?_) h
    simp only [hm, mem_or, mem_single, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hu
    rw [get_board]; exact man_of_free (fun e => hu.1.2 e.symm) (fun e => hu.2 e.symm) hu.1.1 ne
  | false =>
    simp only [q, Bool.false_eq_true, ite_false] at h
    obtain ⟨Y, hY, h⟩ := mem_hop h
    exact ⟨Y, hY, by rw [show m.third = ⟨.white, .knight⟩ by simp [third, q]]; exact h⟩

theorem path_line {u : Square} {x y : Int} : ∀ {n s}, u ∈ path (x, y) n s → ∃ i : Int, 1 ≤ i ∧ (u.file : Int) = s.file + i * x ∧ (u.rank : Int) = s.rank + i * y
  | 0, s, h => by simp [path] at h
  | n + 1, s, h => by
    rw [path] at h
    cases e : s.step (x, y) with
    | none => simp [e] at h
    | some v =>
      simp only [e, List.mem_cons] at h
      have ⟨e1, e2⟩ := step_iff.1 e
      simp only at e1 e2
      rcases h with rfl | h
      · exact ⟨1, by omega, by omega, by omega⟩
      · obtain ⟨i, h0, h1, h2⟩ := path_line h
        exact ⟨i + 1, by omega, by rw [h1, e1, Int.add_mul]; omega, by rw [h2, e2, Int.add_mul]; omega⟩

/-- No man attacks his own square. -/
theorem not_self (m : Men) {b : Board} {X : Square} : X ∉ b.attacks m.third X := by
  unfold Men.third
  cases m.queen with
  | true =>
    simp only [ite_true]
    intro h
    obtain ⟨⟨x, y⟩, hd, h⟩ := List.mem_flatMap.1 h
    obtain ⟨i, h0, h1, h2⟩ := path_line (path_of_line h)
    have h1 : i * -x = 0 := by omega
    have h2 : i * -y = 0 := by omega
    rcases Int.mul_eq_zero.1 h1 with h1 | h1
    · omega
    rcases Int.mul_eq_zero.1 h2 with h2 | h2
    · omega
    have hx : x = 0 := by omega
    have hy : y = 0 := by omega
    subst hx; subst hy; revert hd; decide
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    intro h
    obtain ⟨⟨x, y⟩, hd, e⟩ := List.mem_filterMap.1 h
    rw [step_iff] at e; simp only [leaps, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hd; simp only at e; omega

theorem lookW_ok {posts : List Square} {b : Words} (hb : OkB m n b) (K k : Square) (s : Known) (h : KnownW m (n + 1) s) :
    KnownW m (n + 1) (lookW (setting memo posts m) b K k s) := by
  intro c hc
  simp only [lookW]
  refine foldl_inv (P := fun s : Known => Each (fun K k X => WinW m K k X c) s.now ∧ Each (fun K k X => WinW m K k X c) s.new) _ _ (fun s t ht hs => ?_) ?_
  · -- the king comes from `t`
    split
    · exact hs
    rename_i no
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at no
    refine add_each hs.1 hs.2 fun X hX => ?_
    simp only [mem_and, mem_not, mem_or, mem_single, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at hX
    obtain ⟨hX, oX, kX⟩ := hX
    have w := hb K k _ (c + 1) (by omega) (mem_along hX).1
    have f := w.1
    rw [get_nbrs] at ht
    have tk : t ≠ k := no.2
    have ok : m.Fits t k X := ⟨tk, fun h => (by have a := mem_near.2 (near_symm h); rw [no.1.2] at a; cases a), no.1.1, f.freek, oX, fun e => kX e.symm⟩
    refine win_king_steps ok (by omega) (near_symm ht) f.kings f.freeK (fun e => ?_) w
    by_cases h : X = t
    · exact near_ne ht (by rw [← h, e])
    · exact (mem_along hX).2 h e.symm
  · -- the third man
    refine add_each (h c hc).1 (h c hc).2 fun X hX => ?_
    simp only [mem_and, mem_not, mem_or, mem_single, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at hX
    obtain ⟨hX, ⟨oX, kX⟩, KX⟩ := hX
    obtain ⟨Y, hY, hit⟩ := comes_attacks (m := m) rfl rfl hX
    simp only [mem_and, mem_not, mem_single, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hY
    have w := hb K k Y (c + 1) (by omega) hY.1
    have f := w.1
    have ok : m.Fits K k X := ⟨f.kings, f.far, f.freeK, f.freek, oX, fun e => kX e.symm⟩
    by_cases e : Y = X
    · subst e; exact absurd hit (not_self m)
    · exact win_third_steps ok (by omega) (fun e => KX e.symm) hit (fun e => hY.2 e.symm) f.other f.freeX e w

/-! ## All rounds -/

theorem fresh_rows {m : Men} {n : Nat} {s : Known} (r : Rows) : (KnownW m n s → KnownW m n { s with rows := r }) ∧ (KnownB m n s → KnownB m n { s with rows := r }) :=
  ⟨fun h c hc => h c hc, fun h c hc => h c hc⟩

theorem half_B (T : memo.True) (ap : m.Apart) {posts : List Square} {todo r : Rows} {w b : Known} (hw : KnownW m n w) (hb : KnownB m n b) :
    KnownB m n (eachPair (lookB (setting memo posts m) w.now) todo { b with rows := r }) :=
  eachPair_inv (P := KnownB m n) (lookB_ok T ap fun K k X c hc h => (hw c hc).1 K k X h) todo ((fresh_rows r).2 hb)

theorem half_W {posts : List Square} {todo r : Rows} {w b : Known} (hw : KnownW m n w) (hb : KnownB m n b) :
    KnownW m (n + 1) (eachPair (lookW (setting memo posts m) b.new) todo { w with rows := r }) :=
  eachPair_inv (P := KnownW m (n + 1)) (lookW_ok fun K k X c hc h => (hb c hc).2 K k X h) todo ((fresh_rows r).1 fun c hc => hw c (by omega))

theorem rounds_zero (S : Setting) (todo : Rows) (w b : Known) : rounds S 0 todo w b = (w.now, b.now) := rfl

theorem rounds_succ (S : Setting) (f : Nat) (todo : Rows) (w b : Known) : ∃ b1 w1, b1 = eachPair (lookB S w.now) todo { b with rows := noRows } ∧
    w1 = eachPair (lookW S b1.new) b1.rows { w with rows := noRows } ∧
    (rounds S (f + 1) todo w b = (w.now, b1.now) ∨ rounds S (f + 1) todo w b = (w1.now, b1.now) ∨ rounds S (f + 1) todo w b = rounds S f (w1.rows.map spread) w1 b1) := by
  refine ⟨_, _, rfl, rfl, ?_⟩
  rw [rounds]; dsimp only
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

theorem rounds_ok (T : memo.True) (ap : m.Apart) {posts : List Square} : ∀ (f n : Nat) (todo : Rows) (w b : Known), n + f ≤ 49 → KnownW m n w → KnownB m n b →
    Each (fun K k X => WinW m K k X 0) (rounds (setting memo posts m) f todo w b).1 ∧ Each (fun K k X => WinB m K k X 0) (rounds (setting memo posts m) f todo w b).2 := by
  intro f
  induction f with
  | zero => intro n todo w b hn hw hb; rw [rounds_zero]; exact ⟨(hw 0 (by omega)).1, (hb 0 (by omega)).1⟩
  | succ f ih =>
    intro n todo w b hn hw hb
    obtain ⟨b1, w1, e1, e2, h⟩ := rounds_succ (setting memo posts m) f todo w b
    have hb1 : KnownB m n b1 := by rw [e1]; exact half_B T ap hw hb
    have hw1 : KnownW m (n + 1) w1 := by rw [e2]; exact half_W hw hb1
    rcases h with h | h | h <;> rw [h]
    · exact ⟨(hw 0 (by omega)).1, (hb1 0 (by omega)).1⟩
    · exact ⟨(hw1 0 (by omega)).1, (hb1 0 (by omega)).1⟩
    · exact ih (n + 1) _ _ _ (by omega) hw1 fun c hc => hb1 c (by omega)

/-! ## Packing -/

theorem rd_keep {v : Words} {i : Pair} (h : mem (rd (keep v) i) X = true) : mem v[i] X = true := by
  unfold keep at h; dsimp only at h
  split at h
  · rename_i all
    have := List.all_eq_true.1 all i (List.mem_finRange i)
    rw [beq_iff_eq] at this; rwa [← this]
  · have : rd .empty i = 0 := by simp only [rd]; rw [dite_eq_right (by show ¬ _ < 0; omega)]
    rw [this] at h; simp at h

theorem rd_empty (i : Pair) : mem (rd .empty i) X = false := by
  have : rd .empty i = 0 := by simp only [rd]; rw [dite_eq_right (by show ¬ _ < 0; omega)]
  rw [this]; exact mem_zero X

theorem apart_of {m : Men} (h1 : m.W &&& m.B = 0) (h2 : m.W &&& m.S = 0) (h3 : m.B &&& m.S = 0) : m.Apart := by
  intro s
  have a := mem_and m.W m.B s; have b := mem_and m.W m.S s; have c := mem_and m.B m.S s
  rw [h1, mem_zero] at a; rw [h2, mem_zero] at b; rw [h3, mem_zero] at c
  grind

attribute [local irreducible] rounds keep

/-- **What `solveOne` finds is true**, if the memo is. -/
theorem solveOne_true (T : memo.True) (posts : List Square) (m : Men) :
    (∀ K k X, mem (rd (solveOne memo posts m).w (idx K k)) X = true → WinW m K k X 0) ∧ (∀ K k X, mem (rd (solveOne memo posts m).b (idx K k)) X = true → WinB m K k X 0) := by
  unfold solveOne
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have ap := apart_of h.1.1 h.1.2 h.2
    have r := rounds_ok (posts := posts) T ap 49 0 (Vector.replicate 64 all) ⟨(setting memo posts m).outW, noWords, noRows⟩ ⟨noWords, noWords, noRows⟩ (by omega)
      (fun c hc => ⟨fun K k X hX => outW_win T ap (by omega) hX, each_none⟩) (fun c hc => ⟨each_none, each_none⟩)
    exact ⟨fun K k X hX => r.1 K k X (rd_keep hX), fun K k X hX => r.2 K k X (rd_keep hX)⟩
  · exact ⟨fun K k X hX => (by rw [rd_empty] at hX; cases hX), fun K k X hX => (by rw [rd_empty] at hX; cases hX)⟩

/-! ## The memo -/

theorem empty_true : Memo.True {} := by
  constructor <;> intro m K k X h
  · simp only [Memo.w, Std.HashMap.getElem?_empty] at h; rw [rd_empty] at h; cases h
  · simp only [Memo.b, Std.HashMap.getElem?_empty] at h; rw [rd_empty] at h; cases h

theorem insert_true (T : memo.True) {r : Stored} (hw : ∀ K k X, mem (rd r.w (idx K k)) X = true → WinW m K k X 0) (hb : ∀ K k X, mem (rd r.b (idx K k)) X = true → WinB m K k X 0) :
    Memo.True (memo.insert m r) := by
  constructor <;> intro m' K k X h
  · simp only [Memo.w, Std.HashMap.getElem?_insert, beq_iff_eq] at h
    by_cases e : m = m'
    · subst e; simp only [ite_true] at h; exact hw K k X h
    · simp only [e, ite_false] at h; exact T.w h
  · simp only [Memo.b, Std.HashMap.getElem?_insert, beq_iff_eq] at h
    by_cases e : m = m'
    · subst e; simp only [ite_true] at h; exact hb K k X h
    · simp only [e, ite_false] at h; exact T.b h

theorem erase_true (T : memo.True) : Memo.True (memo.erase m) := by
  constructor <;> intro m' K k X h
  · simp only [Memo.w, Std.HashMap.getElem?_erase, beq_iff_eq] at h
    by_cases e : m = m'
    · simp only [e, ite_true] at h; rw [rd_empty] at h; cases h
    · simp only [e, ite_false] at h; exact T.w h
  · simp only [Memo.b, Std.HashMap.getElem?_erase, beq_iff_eq] at h
    by_cases e : m = m'
    · simp only [e, ite_true] at h; rw [rd_empty] at h; cases h
    · simp only [e, ite_false] at h; exact T.b h

end Solve
