import Solver.Moves
import Solver.Program

/-! # White's side of the solver: what it marks as won with White to move is won -/

namespace Solve

open Men

/-- White to move, the clock at `c`: White wins, with the 50-move rule. -/
def WinW (m : Men) (K k X : Square) (c : Nat) : Prop := m.Fits K k X ∧ Wins .white (⟨⟨m.board K k X, .white, none⟩, c⟩ : Clocked)
/-- The same with Black to move, in a legal position. -/
def WinB (m : Men) (K k X : Square) (c : Nat) : Prop := m.Fits K k X ∧ mem (threat m) K = false ∧ Wins .white (⟨⟨m.board K k X, .black, none⟩, c⟩ : Clocked)

/-- Everything in the memo is true. -/
structure Memo.True (memo : Memo) : Prop where
  w : ∀ {m K k X}, mem (rd (memo.w m) (idx K k)) X = true → WinW m K k X 0
  b : ∀ {m K k X}, mem (rd (memo.b m) (idx K k)) X = true → WinB m K k X 0

theorem get_ofFn {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) : (Vector.ofFn f)[i] = f i := by simp

@[simp] theorem kingW_idx (K k : Square) : kingW (idx K k) = K := by simp only [kingW, idx, Fin.ext_iff]; omega
@[simp] theorem kingB_idx (K k : Square) : kingB (idx K k) = k := by simp only [kingB, idx, Fin.ext_iff]; omega

theorem mem_along {x : UInt64} {K t X : Square} (h : mem (along x K t) X = true) : mem x (if X = K then t else X) = true ∧ (X ≠ K → X ≠ t) := by
  simp only [along, mem_or, mem_and, mem_not, mem_single, mem_ite, mem_zero] at h; grind

section
variable {m n : Men} {K k X K' X' s t : Square} {c : Nat} {x : Man}

theorem man_free (h : m.man K k X t = none) : t ≠ K ∧ t ≠ k ∧ mem m.occ t = false ∧ t ≠ X := by
  rw [mem_occ]; revert h; unfold man; (repeat' split) <;> simp_all

theorem man_of_free (hK : t ≠ K) (hk : t ≠ k) (ht : mem m.occ t = false) (hX : t ≠ X) : m.man K k X t = none := by
  unfold man; rw [mem_occ] at ht; grind

theorem man_K : m.man K k X K = some ⟨.white, .king⟩ := by simp [man]
theorem man_k (h : K ≠ k) : m.man K k X k = some ⟨.black, .king⟩ := by unfold man; rw [ite_eq_right (fun e => h e.symm), ite_eq_left rfl]

theorem man_third (f : m.Fits K k X) (hX : X ≠ K) : m.man K k X X = some m.third := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := f; unfold man; rw [mem_occ] at h5; grind

theorem man_B (f : m.Fits K k X) (ap : m.Apart) (h : mem m.B t = true) : m.man K k X t = some ⟨.black, .pawn⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := f; have := ap t; rw [mem_occ] at *; unfold man; grind

theorem man_W (f : m.Fits K k X) (h : mem m.W t = true) : m.man K k X t = some ⟨.white, .pawn⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := f; rw [mem_occ] at *; unfold man; grind

theorem man_S (f : m.Fits K k X) (ap : m.Apart) (h : mem m.S t = true) : m.man K k X t = some ⟨.white, .knight⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := f; have := ap t; rw [mem_occ] at *; unfold man; grind

/-- White moves his king or his third man, and what comes out is won. -/
theorem win_piece (f : m.Fits K k X) (lt : c < 100) (hs : m.man K k X s = some x) (side : x.side = .white) (np : x.kind ≠ .pawn)
    (ht : t ∈ (m.board K k X).attacks x s) (free : ∀ y, m.man K k X t = some y → y.side = .black)
    (e : go (m.board K k X) s t x = n.board K' k X') (w : WinB n K' k X' (if m.man K k X t = none then c + 1 else 0)) : WinW m K k X c := by
  refine ⟨f, ?_⟩
  obtain ⟨f', th, w⟩ := w
  have mv := piece_move (p := ⟨m.board K k X, .white, none⟩) (s := s) (t := t) (x := x) lt (by simp only [get_board]; exact hs) side np ht
    (by simp only [get_board]; intro y hy; rw [free y hy]; decide) (by simp only [e]; exact safe_white f' th)
  simp only [get_board, e] at mv
  exact wins_of_move rfl mv w

theorem win_king_steps (f : m.Fits K k X) (lt : c < 100) (near : t ∈ around.filterMap K.step) (hk : t ≠ k) (ht : mem m.occ t = false) (hX : t ≠ X)
    (w : WinB m t k (if X = K then t else X) (c + 1)) : WinW m K k X c := by
  have free : m.man K k X t = none := man_of_free (near_ne near) hk ht hX
  exact win_piece f lt (s := K) (x := ⟨.white, .king⟩) (by simp [man]) rfl (by decide) near (by simp [free]) (board_kingW f) (by rw [ite_eq_left free]; exact w)

theorem win_king_takes (f : m.Fits K k X) (ap : m.Apart) (lt : c < 100) (near : t ∈ around.filterMap K.step) (ht : mem m.B t = true)
    (w : WinB (m.without t) t k (if X = K then t else X) 0) : WinW m K k X c := by
  have foe := man_B f ap ht
  exact win_piece f lt (s := K) (x := ⟨.white, .king⟩) (by simp [man]) rfl (by decide) near (by rw [foe]; rintro _ ⟨⟩; rfl) (board_kingW_takes f)
    (by rw [show (if m.man K k X t = none then c + 1 else 0) = 0 by rw [foe]; simp]; exact w)

theorem win_third_steps (f : m.Fits K k X) (lt : c < 100) (hX : X ≠ K) (hit : t ∈ (m.board K k X).attacks m.third X) (hK : t ≠ K) (hk : t ≠ k) (ht : mem m.occ t = false) (ne : t ≠ X)
    (w : WinB m K k t (c + 1)) : WinW m K k X c := by
  have free : m.man K k X t = none := man_of_free hK hk ht ne
  exact win_piece f lt (man_third f hX) rfl (by rw [third_kind]; split <;> decide) hit (by simp [free]) (board_third f hX hK hk ht) (by rw [ite_eq_left free]; exact w)

theorem win_third_takes (f : m.Fits K k X) (ap : m.Apart) (lt : c < 100) (hX : X ≠ K) (hit : t ∈ (m.board K k X).attacks m.third X) (ht : mem m.B t = true)
    (w : WinB (m.without t) K k t 0) : WinW m K k X c := by
  have foe := man_B f ap ht
  exact win_piece f lt (man_third f hX) rfl (by rw [third_kind]; split <;> decide) hit (by rw [foe]; rintro _ ⟨⟩; rfl)
    (board_third_takes f hX (by rw [mem_occ, ht]; simp)) (by rw [show (if m.man K k X t = none then c + 1 else 0) = 0 by rw [foe]; simp]; exact w)

/-- A white pawn moves, and what comes out is won. -/
theorem win_pawn (f : m.Fits K k X) (lt : c < 100) (hs : mem m.W s = true)
    (hx : (t.rank ≠ 0 ∧ t.rank ≠ 7 ∧ x = ⟨.white, .pawn⟩) ∨ (t.rank = 7 ∧ x = ⟨.white, .queen⟩))
    (ht : (s.step (0, 1) = some t ∧ m.man K k X t = none) ∨ (t ∈ aheadW s ∧ ∃ y, m.man K k X t = some y ∧ y.side = .black))
    (e : go (m.board K k X) s t x = n.board K k X') (w : WinB n K k X' 0) : WinW m K k X c := by
  refine ⟨f, ?_⟩
  obtain ⟨f', th, w⟩ := w
  have mv := pawn_move (p := ⟨m.board K k X, .white, none⟩) (s := s) (t := t) (x := x) lt (by simp only [get_board]; exact man_W f hs)
    (by
      simp only [Position.arrive]
      rcases hx with ⟨h0, h7, rfl⟩ | ⟨h7, rfl⟩
      · simp [h0, h7]
      · simp [h7])
    (by
      simp only [get_board]
      rcases ht with h | ⟨h, y, hy, side⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, y, hy, by rw [side]; decide⟩)
    (by simp only [e]; exact safe_white f' th)
  simp only [e] at mv
  exact wins_of_move rfl mv w

theorem win_pawn_twice (f : m.Fits K k X) (ap : m.Apart) (lt : c < 100) (hs : mem m.W s = true) (home : s.rank = 1) {u : Square}
    (h1 : s.step (0, 1) = some t) (h2 : m.man K k X t = none) (h3 : s.step (0, 2) = some u) (h4 : m.man K k X u = none) (safe : mem (threat m) t = false)
    (w : WinB (m.moveW s u) K k X 0) : WinW m K k X c := by
  refine ⟨f, ?_⟩
  obtain ⟨f', th, w⟩ := w
  obtain ⟨hK, hk, hu, _⟩ := man_free h4
  have e := board_pawnW f ap hs hK hk (t := u)
  have mv := double_move (p := ⟨m.board K k X, .white, none⟩) (s := s) (t := t) (u := u) rfl lt (by simp only [get_board]; exact man_W f hs) home h1 (by simp only [get_board]; exact h2) h3
    (by simp only [get_board]; exact h4)
    (by
      simp only [e, get_board]
      intro v hv hit
      have : mem m.B v = true := by rcases man_black hv rfl with ⟨_, h⟩ | ⟨h, _⟩; · cases h
                                    · exact h
      rw [mem_threat.2 ⟨v, this, hit⟩] at safe; cases safe)
    (by simp only [e]; exact safe_white f' th)
  simp only [e] at mv
  exact wins_of_move rfl mv w

end

/-! ## The words -/

theorem mem_every {α : Type} {f : α → UInt64} {X : Square} : ∀ {l : List α} {acc : UInt64}, mem (every f l acc) X = true → mem acc X = true ∧ ∀ e ∈ l, mem (f e) X = true
  | [], acc, h => ⟨h, by simp⟩
  | a :: l, acc, h => by
    rw [every] at h
    split at h
    · simp at h
    · obtain ⟨h1, h2⟩ := mem_every h
      simp only [mem_and, Bool.and_eq_true] at h1
      exact ⟨h1.1, by simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨h1.2, h2⟩⟩

variable {memo : Memo} {m : Men} {K k X : Square} {c : Nat}

theorem wordT_win (T : memo.True) (ap : m.Apart) (f : m.Fits K k X) (lt : c < 100) {e : Way} (he : e ∈ waysT memo m) (h : mem (wordT m.queen K k e) X = true) : WinW m K k X c := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
  rw [mem_squares] at ht
  simp only [wordT, mem_or, mem_ite, mem_zero, Bool.or_eq_true, Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact win_king_takes f ap lt (mem_near.1 h1) ht (T.b (mem_along h2).1)
  · refine win_third_takes f ap lt (hits_ne h2) (hits_attacks h2 fun u h1 h2 h3 h4 => ?_) ht (T.b h1)
    simp only [mem_or, mem_single, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h1
    rw [get_board]; exact man_of_free h2 (fun e => h1.2 e.symm) h1.1 h4

theorem wordW_win (T : memo.True) (ap : m.Apart) (f : m.Fits K k X) (lt : c < 100) {e : Way} (he : e ∈ waysW memo m) (h : mem (wordW K k e) X = true) : WinW m K k X c := by
  obtain ⟨s, hs, he⟩ := List.mem_flatMap.1 he
  rw [mem_squares] at hs
  have h : (mem e.path K = false ∧ mem e.path k = false) ∧ mem (rd e.table (idx K k)) X = true ∧ mem e.path X = false := by
    simp only [wordW, mem_ite, mem_zero, mem_and, mem_not] at h; grind
  obtain ⟨⟨pK, pk⟩, hr, pX⟩ := h
  rcases List.mem_append.1 he with he | he
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨hit, hB, r7⟩ := ht
    have r0 : t.rank ≠ 0 := by
      obtain ⟨d, hd, e⟩ := List.mem_filterMap.1 hit
      have := (step_iff.1 e).2
      have : d.2 = 1 := by revert hd; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (rfl | rfl) <;> rfl
      omega
    exact win_pawn f lt hs (Or.inl ⟨r0, r7, rfl⟩) (Or.inr ⟨hit, _, man_B f ap hB, rfl⟩) (board_pawnW_takes f ap hs hB) (T.b hr)
  · cases ht : s.step (0, 1) with
    | none => simp [ht] at he
    | some t =>
      have r0 : t.rank ≠ 0 := by have := (step_iff.1 ht).2; simp only at this; omega
      simp only [ht] at he
      split at he
      · cases he
      · rename_i no
        simp only [not_or, Bool.not_eq_true] at no
        rcases List.mem_cons.1 he with rfl | he
        · simp only [mem_single, decide_eq_false_iff_not] at pK pk pX
          exact win_pawn f lt hs (Or.inl ⟨r0, no.1, rfl⟩) (Or.inl ⟨ht, man_of_free pK pk no.2 pX⟩) (board_pawnW f ap hs pK pk) (T.b hr)
        · split at he
          · rename_i home
            cases hu : s.step (0, 2) with
            | none => simp [hu] at he
            | some u =>
              simp only [hu] at he
              split at he
              · cases he
              · rename_i free
                rw [List.mem_singleton] at he; subst he
                simp only [mem_or, mem_single, Bool.or_eq_false_iff, decide_eq_false_iff_not] at pK pk pX
                exact win_pawn_twice f ap lt hs home.1 ht (man_of_free pK.1 pk.1 no.2 pX.1) hu (man_of_free pK.2 pk.2 (by simpa using free) pX.2) home.2 (T.b hr)
          · cases he

theorem wordN_win (T : memo.True) (ap : m.Apart) (f : m.Fits K k X) (lt : c < 100) {posts : List Square} {e : Way} (he : e ∈ waysN memo posts m) (h : mem (wordN K k e) X = true) : WinW m K k X c := by
  unfold waysN at he
  split at he
  · cases he
  rename_i no
  simp only [not_or, Bool.not_eq_true, ne_eq, Classical.not_not] at no
  obtain ⟨s, hs, he⟩ := List.mem_flatMap.1 he
  rw [mem_squares] at hs
  cases ht : s.step (0, 1) with
  | none => simp [ht] at he
  | some t =>
    simp only [ht] at he
    split at he
    · cases he
    rename_i free
    simp only [not_or, ne_eq, Classical.not_not, Bool.not_eq_true] at free
    have h : e.t ≠ K ∧ e.t ≠ k ∧ mem (rd e.table (idx K k)) e.t = true ∧ mem (if e.path == 0 then single K else e.path) X = true := by
      simp only [wordN, mem_ite, mem_zero] at h ⊢; grind
    obtain ⟨hK, hk, hr, hX⟩ := h
    have key : e.t = t ∧ t ≠ X ∧ e.table = memo.b (m.crown s (if X = K then 0 else single X)) := by
      rcases List.mem_cons.1 he with rfl | he
      · simp only [beq_self_eq_true, ite_true, mem_single, decide_eq_true_eq] at hX
        subst hX; exact ⟨rfl, hK, by simp⟩
      · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 he
        have hn : n ≠ t := by simpa using (List.mem_filter.1 hn).2
        have ne : (single n == 0) = false := by
          rw [beq_eq_false_iff_ne]; intro e; have : mem (single n) n = true := by simp
          rw [e] at this; simp at this
        simp only [ne, Bool.false_eq_true, ite_false, mem_single, decide_eq_true_eq] at hX
        subst hX
        have w := T.b hr
        have nK : n ≠ K := by
          rintro rfl; have := w.1.freeK; rw [mem_occ] at this; simp [crown] at this
        exact ⟨rfl, fun e => hn e.symm, by simp [nK]⟩
    obtain ⟨rfl, tX, et⟩ := key
    rw [et] at hr
    exact win_pawn f lt hs (Or.inr ⟨free.1, rfl⟩) (Or.inl ⟨ht, man_of_free hK hk free.2 tX⟩) (board_queen f ap no.1 no.2 hs hK hk free.2 tX) (T.b hr)

/-- Every bit of `outW` is a win. -/
theorem outW_win (T : memo.True) (ap : m.Apart) (lt : c < 100) {posts : List Square} (h : mem (outWordW memo posts m)[idx K k] X = true) : WinW m K k X c := by
  simp only [outWordW, get_ofFn, kingW_idx, kingB_idx] at h
  split at h
  · simp at h
  · rename_i no
    simp only [not_or, Bool.not_eq_true] at no
    simp only [mem_and, mem_or, mem_not, mem_single, Bool.and_eq_true, Bool.or_eq_true, mem_gather, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
    obtain ⟨h, hX, hk⟩ := h
    have f : m.Fits K k X := ⟨no.1, fun h => (by have a := mem_near.2 h; rw [no.2.2.2] at a; cases a), no.2.1, no.2.2.1, hX, fun e => hk e.symm⟩
    rcases h with (⟨e, he, h⟩ | ⟨e, he, h⟩) | ⟨e, he, h⟩
    · exact wordT_win T ap f lt he h
    · exact wordW_win T ap f lt (List.mem_filter.1 he).1 h
    · exact wordN_win T ap f lt (List.mem_filter.1 he).1 h

/-! ## Inside the structure -/

theorem mem_hop {b : UInt64} {X : Square} (h : mem (hop b) X = true) : ∃ Y, mem b Y = true ∧ Y ∈ leaps.filterMap X.step := by
  have col : ∀ {n : UInt64} {s : Square}, (n = 0xFEFEFEFEFEFEFEFE → mem n s = true → 1 ≤ s.file) ∧ (n = 0x7F7F7F7F7F7F7F7F → mem n s = true → s.file ≤ 6) ∧
      (n = 0xFCFCFCFCFCFCFCFC → mem n s = true → 2 ≤ s.file) ∧ (n = 0x3F3F3F3F3F3F3F3F → mem n s = true → s.file ≤ 5) := by
    intro n s; refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> revert s <;> decide
  have key : ∀ {Y : Square} (d : Int × Int), d ∈ leaps → (Y.file : Int) = X.file + d.1 → (Y.rank : Int) = X.rank + d.2 → Y ∈ leaps.filterMap X.step :=
    fun d hd h1 h2 => List.mem_filterMap.2 ⟨d, hd, step_iff.2 ⟨h1, h2⟩⟩
  simp only [hop, mem_or, mem_and, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ((((((⟨h, a⟩ | ⟨h, a⟩) | ⟨h, a⟩) | ⟨h, a⟩) | ⟨h, a⟩) | ⟨h, a⟩) | ⟨h, a⟩) | ⟨h, a⟩
  · obtain ⟨Y, e, hY⟩ := mem_shiftLeft (by decide) h; have := col.1 rfl a
    exact ⟨Y, hY, key (-1, -2) (by decide) (by simp only [Square.file, Square.rank] at *; have : (17 : UInt64).toNat = 17 := rfl; omega) (by simp only [Square.file, Square.rank] at *; have : (17 : UInt64).toNat = 17 := rfl; omega)⟩
  · obtain ⟨Y, e, hY⟩ := mem_shiftLeft (by decide) h; have := col.2.1 rfl a
    exact ⟨Y, hY, key (1, -2) (by decide) (by simp only [Square.file, Square.rank] at *; have : (15 : UInt64).toNat = 15 := rfl; omega) (by simp only [Square.file, Square.rank] at *; have : (15 : UInt64).toNat = 15 := rfl; omega)⟩
  · obtain ⟨Y, e, hY⟩ := mem_shiftLeft (by decide) h; have := col.2.2.1 rfl a
    exact ⟨Y, hY, key (-2, -1) (by decide) (by simp only [Square.file, Square.rank] at *; have : (10 : UInt64).toNat = 10 := rfl; omega) (by simp only [Square.file, Square.rank] at *; have : (10 : UInt64).toNat = 10 := rfl; omega)⟩
  · obtain ⟨Y, e, hY⟩ := mem_shiftLeft (by decide) h; have := col.2.2.2 rfl a
    exact ⟨Y, hY, key (2, -1) (by decide) (by simp only [Square.file, Square.rank] at *; have : (6 : UInt64).toNat = 6 := rfl; omega) (by simp only [Square.file, Square.rank] at *; have : (6 : UInt64).toNat = 6 := rfl; omega)⟩
  · obtain ⟨Y, e, hY⟩ := mem_shiftRight (by decide) h; have := col.2.1 rfl a
    exact ⟨Y, hY, key (1, 2) (by decide) (by simp only [Square.file, Square.rank] at *; have : (17 : UInt64).toNat = 17 := rfl; omega) (by simp only [Square.file, Square.rank] at *; have : (17 : UInt64).toNat = 17 := rfl; omega)⟩
  · obtain ⟨Y, e, hY⟩ := mem_shiftRight (by decide) h; have := col.1 rfl a
    exact ⟨Y, hY, key (-1, 2) (by decide) (by simp only [Square.file, Square.rank] at *; have : (15 : UInt64).toNat = 15 := rfl; omega) (by simp only [Square.file, Square.rank] at *; have : (15 : UInt64).toNat = 15 := rfl; omega)⟩
  · obtain ⟨Y, e, hY⟩ := mem_shiftRight (by decide) h; have := col.2.2.2 rfl a
    exact ⟨Y, hY, key (2, 1) (by decide) (by simp only [Square.file, Square.rank] at *; have : (10 : UInt64).toNat = 10 := rfl; omega) (by simp only [Square.file, Square.rank] at *; have : (10 : UInt64).toNat = 10 := rfl; omega)⟩
  · obtain ⟨Y, e, hY⟩ := mem_shiftRight (by decide) h; have := col.2.2.1 rfl a
    exact ⟨Y, hY, key (-2, 1) (by decide) (by simp only [Square.file, Square.rank] at *; have : (6 : UInt64).toNat = 6 := rfl; omega) (by simp only [Square.file, Square.rank] at *; have : (6 : UInt64).toNat = 6 := rfl; omega)⟩

end Solve
