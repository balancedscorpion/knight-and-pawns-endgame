import Solver.White

/-! # Black's side of the solver: what it marks with Black to move is won for White, whatever Black does -/

namespace Solve

open Men

section
variable {memo : Memo} {m : Men} {K k X s t : Square} {c : Nat} {x : Man} {b : Board} {occ : UInt64}

theorem hits_ne_goal {queen : Bool} (h : mem (hitsOf queen occ K t) X = true) : X ≠ t := by
  unfold hitsOf at h
  cases queen with
  | true =>
    simp only [ite_true] at h
    have := slides_not_occ h
    simp only [mem_or, mem_single, Bool.or_eq_false_iff, decide_eq_false_iff_not] at this
    exact fun e => this.2 e.symm
  | false =>
    simp only [Bool.false_eq_true, ite_false, mem_and, Bool.and_eq_true] at h
    have := mem_leap.1 h.1
    rintro rfl
    obtain ⟨⟨x, y⟩, hd, e⟩ := List.mem_filterMap.1 this
    rw [step_iff] at e; simp only [leaps, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hd; simp only at e; omega

/-- After Black's move his king is on `t`, and White's third man attacks it: the move wasn't legal. -/
theorem not_hit (king : b[t] = some ⟨.black, .king⟩) (third : X ≠ K → b[X] = some m.third) (free : ∀ u, mem occ u = false → u ≠ K → u ≠ t → u ≠ X → b[u] = none)
    (legal : b.inCheck .black = false) : mem (hitsOf m.queen occ K t) X = false := by
  cases h : mem (hitsOf m.queen occ K t) X with
  | false => rfl
  | true =>
    rw [check_of king (third (hits_ne h)) rfl (hits_attacks h free)] at legal; cases legal

theorem not_near (king : b[t] = some ⟨.black, .king⟩) (white : b[K] = some ⟨.white, .king⟩) (legal : b.inCheck .black = false) : t ∉ around.filterMap K.step := by
  intro h; rw [check_of king white rfl h] at legal; cases legal

theorem not_guard {n : Men} (king : b[t] = some ⟨.black, .king⟩) (hW : ∀ s, mem n.W s = true → s ≠ t → b[s] = some ⟨.white, .pawn⟩) (hS : ∀ s, mem n.S s = true → s ≠ t → b[s] = some ⟨.white, .knight⟩)
    (legal : b.inCheck .black = false) : mem (guard n) t = false := by
  cases h : mem (guard n) t with
  | false => rfl
  | true => rw [check_of_guard king hW hS h] at legal; cases legal

/-! ## Black's king -/

theorem king_takes (T : memo.True) (f : m.Fits K k X) (ap : m.Apart) (near : t ∈ around.filterMap k.step) (ht : mem m.W t = true ∨ mem m.S t = true)
    (legal : (go (m.board K k X) k t ⟨.black, .king⟩).inCheck .black = false) (h : ∀ e ∈ waysK memo m, mem (wordK m.queen K k e) X = true) : WinW (m.without t) K t X 0 := by
  have hocc : mem m.occ t = true := by rw [mem_occ]; grind
  rw [board_kingB_takes f hocc] at legal
  have tK : t ≠ K := by rintro rfl; exact f.far (near_symm near)
  have hb : ∀ s, ((m.without t).board K t X)[s] = (m.without t).man K t X s := get_board _ _ _ _
  have f0 := f; obtain ⟨h1, h2, h3, h4, h5, h6⟩ := f0; rw [mem_occ] at h3 h4 h5
  have w := h _ (List.mem_map.2 ⟨t, by simp [mem_or, ht], rfl⟩)
  have a1 := not_near (K := K) (by rw [hb]; exact man_k tK.symm) (by rw [hb]; exact man_K) legal
  have a2 : mem (guard m) t = false := by
    refine not_guard (by rw [hb]; exact man_k tK.symm) (fun s hs ne => ?_) (fun s hs ne => ?_) legal
    · rw [hb]; unfold man; simp only [mem_without]; grind
    · have := ap s; rw [hb]; unfold man; simp only [mem_without]; grind
  have a3 : mem (hitsOf m.queen (m.occ &&& ~~~single t) K t) X = false := by
    refine not_hit (by rw [hb]; exact man_k tK.symm) (fun ne => ?_) (fun u hu h1 h2 h3 => ?_) legal
    · rw [hb]; unfold man; simp only [mem_without, third, without_queen]; grind
    · rw [hb]; simp only [mem_and, mem_not, mem_single, mem_occ] at hu; unfold man; simp only [mem_without]; grind
  simp only [wordK, mem_near.2 near, a2, a3, mem_ite, mem_or, mem_all, Bool.or_false, Bool.not_false, Bool.and_true, Bool.true_and,
    Bool.not_eq_true'] at w
  rw [ite_eq_left (by rw [Bool.eq_false_iff]; exact fun h => a1 (mem_near.1 h))] at w
  exact T.w w

/-! ## A pawn's move that leaves a pawn on the board -/

/-- A pawn has moved to `t`; White's pawns and standing knights are still where they were, and the kings, too. -/
theorem pawn_word {n : Men} (T : memo.True) {path : UInt64} (hb : b = n.board K k X) (f : n.Fits K k X) (legal : b.inCheck .black = false)
    (pX : mem path X = false) (h : mem (rd (memo.w n) (idx K k) ||| hitsOf m.queen n.occ K k ||| path) X = true) (q : n.queen = m.queen) : WinW n K k X 0 := by
  subst hb
  have f0 := f; obtain ⟨h1, h2, h3, h4, h5, h6⟩ := f0
  have a3 : mem (hitsOf n.queen n.occ K k) X = false := by
    refine not_hit (by rw [get_board]; exact man_k h1) (fun ne => by rw [get_board]; exact man_third f ne) (fun u hu a b c => by rw [get_board]; exact man_of_free a b hu c) legal
  rw [q] at a3
  simp only [mem_or, a3, pX, Bool.or_false] at h
  exact T.w h

theorem fits_moveB (f : m.Fits K k X) (hK : t ≠ K) (hk : t ≠ k) (hX : t ≠ X) : (m.moveB s t).Fits K k X := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := f
  refine ⟨h1, h2, ?_, ?_, ?_, h6⟩ <;> rw [mem_occ] at * <;> simp only [mem_moveB, moveB_W, moveB_S] <;> grind

theorem apart_moveB (ap : m.Apart) (ht : mem m.occ t = false) : (m.moveB s t).Apart := by
  intro u; have := ap u; rw [mem_occ] at ht; simp only [mem_moveB, moveB_W, moveB_S]; grind

theorem fits_without (f : m.Fits K k X) : (m.without t).Fits K k X := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := f
  refine ⟨h1, h2, ?_, ?_, ?_, h6⟩ <;> rw [mem_occ] at * <;> simp only [mem_without] <;> grind

theorem apart_without (ap : m.Apart) : (m.without t).Apart := by
  intro u; have := ap u; simp only [mem_without]; grind

/-! ## A new man of Black's, whom White takes at once -/

/-- White to move, a new black man on `t`: White's king takes him. -/
theorem retake_king {X' : Square} (f : m.Fits K k X) (near : t ∈ around.filterMap K.step) (side : x.side = .black)
    (hb : ∀ u : Square, b[u] = if t = u then some x else (m.without s).man K k X' u)
    (w : WinB (m.without s) t k (if X' = K then t else X') 0) : Wins .white (⟨⟨b, .white, none⟩, 0⟩ : Clocked) := by
  obtain ⟨f', th, w⟩ := w
  have tK : t ≠ K := near_ne near
  have e : go b K t ⟨.white, .king⟩ = (m.without s).board t k (if X' = K then t else X') := by
    apply Board.ext_squares; intro u
    have h1 := f'.freeK; have h2 := f'.freek; have h3 := f'.freeX; have h4 := f'.kings; have h5 := f'.other; have h6 := f.freeK; have h7 := f.freek; have h8 := f.kings
    rw [mem_occ] at h1 h2 h3 h6 h7
    clear w th f' near f
    rw [get_go, hb, get_board]; unfold man
    generalize hY : (if X' = K then t else X') = Y at *
    have hY : (X' = K ∧ Y = t) ∨ (X' ≠ K ∧ Y = X') := by grind
    simp only [mem_without, third, without_queen] at *
    rcases hY with ⟨rfl, rfl⟩ | ⟨hX, rfl⟩ <;> grind
  have mv := piece_move (p := ⟨b, .white, none⟩) (c := 0) (s := K) (t := t) (x := ⟨.white, .king⟩) (by decide) (by simp only [hb]; rw [ite_eq_right tK]; exact man_K) rfl (by decide) near
    (by simp only [hb]; intro y hy; simp at hy; subst hy; rw [side]; decide) (by simp only [e]; exact safe_white f' th)
  have ne : b[t] ≠ none := by rw [hb]; simp
  simp only [e, ne, ite_false] at mv
  exact wins_of_move rfl mv w

/-- White to move, a new black man on `t`: White's third man takes him. -/
theorem retake_third (f : m.Fits K k X) (hX : X ≠ K) (tK : t ≠ K) (hit : t ∈ b.attacks m.third X) (side : x.side = .black) (tX : t ≠ X)
    (hb : ∀ u : Square, b[u] = if t = u then some x else (m.without s).man K k X u) (w : WinB (m.without s) K k t 0) : Wins .white (⟨⟨b, .white, none⟩, 0⟩ : Clocked) := by
  obtain ⟨f', th, w⟩ := w
  have bX : b[X] = some m.third := by rw [hb, ite_eq_right tX]; exact man_third (m := m.without s) (fits_without f) hX
  have e : go b X t m.third = (m.without s).board K k t := by
    apply Board.ext_squares; intro u
    have h1 := f'.freeK; have h2 := f'.freek; have h3 := f'.freeX; have h4 := f'.kings; have h5 := f'.other; have h6 := (fits_without (t := s) f).freeX; have h7 := f.other
    rw [mem_occ] at h1 h2 h3 h6
    rw [get_go, hb, get_board]; unfold man
    clear w th f' f hit bX
    simp only [mem_without, third, without_queen] at *; grind
  have mv := piece_move (p := ⟨b, .white, none⟩) (c := 0) (s := X) (t := t) (x := m.third) (by decide) bX rfl (by rw [third_kind]; split <;> decide) hit
    (by simp only [hb]; intro y hy; simp at hy; subst hy; rw [side]; decide) (by simp only [e]; exact safe_white f' th)
  have ne : b[t] ≠ none := by rw [hb]; simp
  simp only [e, ne, ite_false] at mv
  exact wins_of_move rfl mv w

/-! ## All of Black's moves -/

/-- What `outB` says, one kind of way out after the other. -/
structure Out (memo : Memo) (m : Men) (K k X : Square) : Prop where
  fits : m.Fits K k X
  safe : mem (threat m) K = false
  takes : ∀ e ∈ waysC memo m, mem (wordC m.queen K k e) X = true
  king : ∀ e ∈ waysK memo m, mem (wordK m.queen K k e) X = true
  /-- If White's men that stand still give check, a pawn's step doesn't help. -/
  rest : mem (guard m) k = false → (∀ e ∈ waysP memo m, mem (wordP m.queen K k e) X = true) ∧ (∀ e ∈ waysX memo m, mem (wordX K k e) X = true) ∧
    (∀ e ∈ waysY memo m, mem (wordY K k e) X = true) ∧ (∀ e ∈ waysQ memo m, mem (wordQ m.queen K k e) X = true)

/-- White's pawns and standing knights still stand there after `s → t`, if `t` was free for them; so their check is still there. -/
theorem still_check (f : m.Fits K k X) (ap : m.Apart) (hs : mem m.B s = true) (hk : t ≠ k) (free : mem m.W t = false ∧ mem m.S t = false)
    (legal : (go (m.board K k X) s t x).inCheck .black = false) : mem (guard m) k = false := by
  have sk : s ≠ k := by rintro rfl; have := f.freek; rw [mem_occ, hs] at this; simp at this
  refine not_guard (by rw [get_go, ite_eq_right hk, ite_eq_right sk, get_board]; exact man_k f.kings) (fun u hu _ => ?_) (fun u hu _ => ?_) legal
  · have h1 : t ≠ u := by rintro rfl; rw [free.1] at hu; cases hu
    have h2 : s ≠ u := by rintro rfl; exact (ap s).1 ⟨hu, hs⟩
    rw [get_go, ite_eq_right h1, ite_eq_right h2, get_board]; exact man_W f hu
  · have h1 : t ≠ u := by rintro rfl; rw [free.2] at hu; cases hu
    have h2 : s ≠ u := by rintro rfl; exact (ap s).2.2 ⟨hs, hu⟩
    rw [get_go, ite_eq_right h1, ite_eq_right h2, get_board]; exact man_S f ap hu

theorem ahead_ne (h : s.step (0, -1) = some t) : s ≠ t := by rintro rfl; rw [step_iff] at h; simp only at h; omega
theorem aheadB_ne (h : t ∈ aheadB s) : s ≠ t := by
  rintro rfl
  obtain ⟨⟨x, y⟩, hd, e⟩ := List.mem_filterMap.1 h
  rw [step_iff] at e; simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hd; simp only at e; omega

theorem every_move (T : memo.True) (ap : m.Apart) (o : Out memo m K k X) {q : Clocked}
    (inner : ∀ t ∈ around.filterMap k.step, t ≠ K → mem m.occ t = false → mem (guard m) t = false → t ∉ around.filterMap K.step → mem (hitsOf m.queen m.occ K t) X = false →
      (t ≠ X → WinW m K t X (c + 1)) ∧ (t = X → WinW m K t K 0))
    (h : Black m K k X c q) : Wins .white q := by
  have f := o.fits
  cases h with
  | @king t near free legal =>
    have tK : t ≠ K := by rintro rfl; exact f.far (near_symm near)
    by_cases hocc : mem m.W t = true ∨ mem m.S t = true
    · have foe : m.man K k X t ≠ none := by
        rcases hocc with h | h
        · rw [man_W f h]; simp
        · rw [man_S f ap h]; simp
      have w := king_takes T f ap near hocc legal o.king
      rw [ite_eq_right foe, board_kingB_takes f (by rw [mem_occ]; grind)]
      exact w.2
    · simp only [not_or, Bool.not_eq_true] at hocc
      have hB : mem m.B t = false := by
        cases h : mem m.B t with
        | false => rfl
        | true => have := free _ (man_B f ap h); cases this
      have ho : mem m.occ t = false := by rw [mem_occ, hocc.1, hocc.2, hB]; rfl
      have tk : t ≠ k := near_ne near
      by_cases tX : t = X
      · subst tX
        rw [board_kingB_third f tK] at legal ⊢
        have ok : m.Fits K t K := ⟨tK.symm, not_near (K := K) (by rw [get_board]; exact man_k tK.symm) (by rw [get_board]; exact man_K) legal, f.freeK, ho, f.freeK, tK.symm⟩
        have g := not_guard (n := m) (by rw [get_board]; exact man_k tK.symm) (fun s hs _ => by rw [get_board]; exact man_W ok hs) (fun s hs _ => by rw [get_board]; exact man_S ok ap hs) legal
        have hit : mem (hitsOf m.queen m.occ K t) t = false := by
          cases h : mem (hitsOf m.queen m.occ K t) t with
          | false => rfl
          | true => exact absurd rfl (hits_ne_goal h)
        have w := (inner t near tK ho g ok.far hit).2 rfl
        rw [ite_eq_right (by rw [man_third f tK]; simp)]; exact w.2
      · rw [board_kingB f tK] at legal ⊢
        have ok : m.Fits K t X := ⟨tK.symm, not_near (K := K) (by rw [get_board]; exact man_k tK.symm) (by rw [get_board]; exact man_K) legal, f.freeK, ho, f.freeX, fun e => tX e.symm⟩
        have g := not_guard (n := m) (by rw [get_board]; exact man_k tK.symm) (fun s hs _ => by rw [get_board]; exact man_W ok hs) (fun s hs _ => by rw [get_board]; exact man_S ok ap hs) legal
        have hit := not_hit (occ := m.occ) (K := K) (m := m) (X := X) (by rw [get_board]; exact man_k tK.symm) (fun ne => by rw [get_board]; exact man_third ok ne)
          (fun u hu a b c => by rw [get_board]; exact man_of_free a b hu c) legal
        have w := (inner t near tK ho g ok.far hit).1 tX
        rw [ite_eq_left (man_of_free tK tk ho tX)]; exact w.2
  | @step s t x pawn one free hx legal =>
    obtain ⟨tK, tk, ho, tX⟩ := man_free free
    have ho' := ho; rw [mem_occ] at ho'
    obtain ⟨hP, _, _, hQ⟩ := o.rest (still_check f ap pawn tk (by grind) legal)
    rcases hx with ⟨r0, rfl⟩ | ⟨r0, side, _, _⟩
    · have w := hP { t, path := single t, occ := (m.moveB s t).occ, table := memo.w (m.moveB s t) }
        (List.mem_flatMap.2 ⟨s, mem_squares.2 pawn, by simp only [one, r0, ho, Bool.false_eq_true, or_self, ite_false]; exact List.mem_cons_self ..⟩)
      simp only [wordP, mem_single, tK, tk, decide_false, Bool.or_self, Bool.false_eq_true, ite_false] at w
      have e := board_pawnB f ap pawn tK tk ho
      rw [e] at legal ⊢
      exact (pawn_word (m := m) T rfl (fits_moveB f tK tk tX) legal (by simp [tX]) w rfl).2
    · have w := hQ { t, occ := (m.without s).occ, table := memo.b (m.without s) }
        (List.mem_flatMap.2 ⟨s, mem_squares.2 pawn, by simp only [one, r0, ho, ne_eq, not_true_eq_false, Bool.false_eq_true, or_self, ite_false]; exact List.mem_singleton.2 rfl⟩)
      have st := ahead_ne one
      have hb : ∀ u : Square, (go (m.board K k X) s t x)[u] = if t = u then some x else (m.without s).man K k X u := by
        intro u; have a := ap u; have b := ap s
        have h1 := f.freeK; have h2 := f.freek; have h3 := f.freeX; rw [mem_occ] at h1 h2 h3
        rw [get_go, get_board]; unfold man; simp only [mem_without, third, without_queen]; clear w legal hP hQ inner; grind
      have hit := not_hit (occ := (m.without s).occ ||| single t) (K := K) (m := m) (X := X) (b := go (m.board K k X) s t x) (t := k) (by rw [hb, ite_eq_right tk]; exact man_k f.kings)
        (fun ne => by rw [hb, ite_eq_right tX]; exact man_third (m := m.without s) (fits_without f) ne)
        (fun u hu a b c => by
          simp only [mem_or, mem_single, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hu
          rw [hb, ite_eq_right hu.2]; exact man_of_free a b hu.1 c) legal
      simp only [wordQ, tK, tk, or_self, ite_false, mem_or, mem_ite, mem_zero, hit, mem_single, tX, decide_false, Bool.or_false, Bool.or_eq_true, Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq] at w
      rcases w with ⟨w1, w2⟩ | ⟨w1, w2⟩
      · exact retake_king f (mem_near.1 w1) side hb (T.b (mem_along w2).1)
      · refine retake_third f (hits_ne w2) tK (hits_attacks w2 fun u h1 h2 h3 h4 => ?_) side tX hb (T.b w1)
        simp only [mem_or, mem_single, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h1
        rw [hb, ite_eq_right (fun e => h3 e.symm)]; exact man_of_free h2 (fun e => h1.2 e.symm) h1.1 h4
  | @twice s t u j pawn home one free two free' legal =>
    obtain ⟨tK, tk, ho, tX⟩ := man_free free
    obtain ⟨uK, uk, ho', uX⟩ := man_free free'
    have ho2 := ho'; rw [mem_occ] at ho2
    obtain ⟨hP, _, _, _⟩ := o.rest (still_check f ap pawn uk (by grind) legal)
    have r0 : t.rank ≠ 0 := by have := (step_iff.1 one).2; simp only at this; omega
    have w := hP { t := u, path := single t ||| single u, occ := (m.moveB s u).occ, table := memo.w (m.moveB s u) }
      (List.mem_flatMap.2 ⟨s, mem_squares.2 pawn, by
        simp only [one, two, r0, ho, ho', home, Bool.false_eq_true, or_self, ite_false, ite_true]; exact List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)⟩)
    simp only [wordP, mem_or, mem_single, tK, tk, uK, uk, decide_false, Bool.or_self, Bool.false_eq_true, ite_false] at w
    have e := board_pawnB f ap pawn uK uk ho'
    rw [e] at legal ⊢
    exact wins_jumped (pawn_word (m := m) T rfl (fits_moveB f uK uk uX) legal (path := single t ||| single u) (by simp [tX, uX]) (by simpa only [mem_or, mem_single] using w) rfl).2
  | @takes s t x y pawn hit foe side hx legal =>
    have hit : t ∈ aheadB s := hit
    have st := aheadB_ne hit
    have tK : t ≠ K := by rintro rfl; have := o.safe; rw [mem_threat.2 ⟨s, pawn, hit⟩] at this; cases this
    have tk : t ≠ k := by rintro rfl; rw [man_k f.kings] at foe; cases foe; cases side
    have sk : s ≠ k := by rintro rfl; have := f.freek; rw [mem_occ, pawn] at this; simp at this
    by_cases hocc : mem m.W t = true ∨ mem m.S t = true
    · -- a man that stands still
      have w := o.takes _ (List.mem_flatMap.2 ⟨s, mem_squares.2 pawn, List.mem_map.2 ⟨t, List.mem_filter.2 ⟨hit, by simp [mem_or, hocc]⟩, rfl⟩⟩)
      have tX : t ≠ X := by rintro rfl; have := f.freeX; rw [mem_occ] at this; grind
      have f' : ((m.without t).moveB s t).Fits K k X := fits_moveB (fits_without f) tK tk tX
      have ap' : ((m.without t).moveB s t).Apart := apart_moveB (apart_without ap) (by rw [mem_occ]; simp [mem_without])
      have hb : ∀ u : Square, (go (m.board K k X) s t x)[u] = if t = u then some x else ((m.without t).moveB s t).man K k X u := by
        intro u; have a := ap u; have b := ap s
        have h1 := f.freeK; have h2 := f.freek; have h3 := f.freeX; rw [mem_occ] at h1 h2 h3
        rw [get_go, get_board]; unfold man
        simp only [mem_without, mem_moveB, third, without_queen, moveB_W, moveB_S, moveB_queen]; clear w legal inner; grind
      have g : mem (guard ((m.without t).moveB s t)) k = false := by
        refine not_guard (by rw [hb, ite_eq_right tk]; exact man_k f.kings) (fun u hu _ => ?_) (fun u hu _ => ?_) legal
        · have ne : t ≠ u := by rintro rfl; simp [mem_without] at hu
          rw [hb, ite_eq_right ne]; exact man_W f' hu
        · have ne : t ≠ u := by rintro rfl; simp [mem_without] at hu
          rw [hb, ite_eq_right ne]; exact man_S f' ap' hu
      have hitn := not_hit (occ := ((m.without t).moveB s t).occ) (K := K) (m := m) (X := X) (b := go (m.board K k X) s t x) (t := k) (by rw [hb, ite_eq_right tk]; exact man_k f.kings)
        (fun ne => by rw [hb, ite_eq_right tX]; exact man_third f' ne)
        (fun u hu a b c => by
          have ne : t ≠ u := by rintro rfl; rw [mem_occ] at hu; simp [mem_moveB] at hu
          rw [hb, ite_eq_right ne]; exact man_of_free a b hu c) legal
      simp only [wordC, g, Bool.false_eq_true, ite_false, mem_or, hitn, Bool.or_false] at w
      rcases hx with ⟨r0, rfl⟩ | ⟨r0, _⟩
      · rw [ite_eq_right r0] at w
        rw [board_pawnB_takes f ap pawn hocc]; exact (T.w w).2
      · rw [ite_eq_left r0] at w
        have : rd .empty (idx K k) = 0 := by simp only [rd]; rw [dite_eq_right (by show ¬ _ < 0; omega)]
        rw [this] at w; simp at w
    · -- the third man
      simp only [not_or, Bool.not_eq_true] at hocc
      have tX : t = X := by unfold man at foe; have := hocc.1; have := hocc.2; grind
      subst tX
      have foe' := f.freeX
      obtain ⟨_, hX, hY, _⟩ := o.rest (still_check f ap pawn tk hocc legal)
      rcases hx with ⟨r0, rfl⟩ | ⟨r0, side', _⟩
      · have w := hX _ (List.mem_flatMap.2 ⟨s, mem_squares.2 pawn, List.mem_map.2 ⟨t, List.mem_filter.2 ⟨hit, by simp [foe', r0]⟩, rfl⟩⟩)
        rw [board_pawnB_third f ap tK pawn]
        have : mem (rd (memo.w (m.moveB s t)) (idx K k)) K = true := by
          simp only [wordX, mem_ite, mem_all, mem_not, mem_single] at w; grind
        exact (T.w this).2
      · have w := hY _ (List.mem_flatMap.2 ⟨s, mem_squares.2 pawn, List.mem_map.2 ⟨t, List.mem_filter.2 ⟨hit, by simp [foe', r0]⟩, rfl⟩⟩)
        have : mem near[K] t = true ∧ mem (rd (memo.b (m.without s)) (idx t k)) t = true := by
          simp only [wordY, mem_ite, mem_all, mem_not, mem_single] at w; grind
        refine retake_king (X' := K) (s := s) (x := x) f (mem_near.1 this.1) side' (fun u => ?_) (by rw [ite_eq_left rfl]; exact T.b this.2)
        have a := ap u; have b := ap s
        have h1 := f.freeK; have h2 := f.freek; have h3 := f.freeX; rw [mem_occ] at h1 h2 h3
        rw [get_go, get_board]; unfold man; simp only [mem_without, third, without_queen]; clear w legal hX hY inner; grind

/-! ## Black isn't stalemated -/

theorem mem_freeP {queen : Bool} : ∀ {l : List Square} {acc : UInt64}, mem (freeP queen K k l acc) X = true →
    mem acc X = true ∨ ∃ t ∈ l, t ≠ K ∧ t ≠ k ∧ t ≠ X ∧ (X = K ∨ mem (reach queen k) X = false)
  | [], acc, h => Or.inl h
  | a :: l, acc, h => by
    rw [freeP] at h
    rcases mem_freeP h with h | ⟨t, ht, h⟩
    · by_cases ha : a = K ∨ a = k
      · rw [ite_eq_left ha] at h; exact Or.inl h
      · rw [ite_eq_right ha] at h
        simp only [mem_or, mem_and, mem_not, mem_single, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h
        rcases h with h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨a, List.mem_cons_self .., fun e => ha (Or.inl e), fun e => ha (Or.inr e), h1, h2.elim Or.inr fun e => Or.inl e.symm⟩
    · exact Or.inr ⟨t, List.mem_cons_of_mem _ ht, h⟩

theorem mem_freeK {queen : Bool} {bad : UInt64} : ∀ {l : List Square} {acc : UInt64}, mem (freeK queen K bad l acc) X = true →
    mem acc X = true ∨ ∃ t ∈ l, mem bad t = false ∧ (X = K ∨ mem (reach queen t) X = false)
  | [], acc, h => Or.inl h
  | a :: l, acc, h => by
    rw [freeK] at h
    split at h
    · rename_i e; left; rw [beq_iff_eq] at e; rw [e]; exact mem_all _
    · rcases mem_freeK h with h | ⟨t, ht, h⟩
      · by_cases ha : mem bad a = true
        · rw [ite_eq_left ha] at h; exact Or.inl h
        · rw [ite_eq_right ha] at h
          simp only [mem_or, mem_not, mem_single, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
          rcases h with (h | h) | h
          · exact Or.inl h
          · exact Or.inr ⟨a, List.mem_cons_self .., by simpa using ha, Or.inr h⟩
          · exact Or.inr ⟨a, List.mem_cons_self .., by simpa using ha, Or.inl h.symm⟩
      · exact Or.inr ⟨t, List.mem_cons_of_mem _ ht, h⟩

/-- White's men after a move of Black's: those that were there before. -/
theorem white_after {u : Square} {y : Man} (h : (go (m.board K k X) s t x)[u] = some y) (hx : x.side = .black) (side : y.side = .white) :
    (u = K ∧ y = ⟨.white, .king⟩) ∨ (mem m.W u = true ∧ y = ⟨.white, .pawn⟩) ∨ (mem m.S u = true ∧ y = ⟨.white, .knight⟩) ∨ (u = X ∧ u ≠ K ∧ y = m.third) := by
  rw [get_go, get_board] at h; unfold man at h; grind (splits := 25)

theorem king_free (lt : c < 100) (near : t ∈ around.filterMap k.step) (occ : mem m.occ t = false) (g : mem (guard m) t = false)
    (far : t ∉ around.filterMap K.step) (r : X = K ∨ mem (reach m.queen t) X = false) (f : m.Fits K k X) : ∃ q, q ∈ Game.moves (⟨⟨m.board K k X, .black, none⟩, c⟩ : Clocked) := by
  have tk := near_ne near
  refine ⟨_, piece_move (p := ⟨m.board K k X, .black, none⟩) (s := k) (t := t) (x := ⟨.black, .king⟩) lt (by rw [get_board]; exact man_k f.kings) rfl (by decide) near ?_ ?_⟩
  · intro y hy; rw [get_board] at hy; rw [mem_occ] at occ; unfold man at hy; have := third_side m; grind
  · refine safe_black (m := m) (K := K) (X := X) (t := t) (fun u hu => ?_) (fun u y hu side => white_after hu rfl side) far g r
    rw [get_go, get_board] at hu; unfold man third at hu; grind

theorem pawn_free (lt : c < 100) (pawn : mem m.B s = true) (one : s.step (0, -1) = some t) (occ : mem m.occ t = false) (tK : t ≠ K) (tk : t ≠ k) (tX : t ≠ X)
    (g : mem (guard m) k = false) (r : X = K ∨ mem (reach m.queen k) X = false) (f : m.Fits K k X) (ap : m.Apart) : ∃ q, q ∈ Game.moves (⟨⟨m.board K k X, .black, none⟩, c⟩ : Clocked) := by
  have r7 : t.rank ≠ 7 := by have := (step_iff.1 one).2; have := rank_lt s; simp only at *; omega
  let x : Man := if t.rank = 0 then ⟨.black, .queen⟩ else ⟨.black, .pawn⟩
  have xs : x.side = .black := by show Man.side (if _ then _ else _) = _; split <;> rfl
  have xk : x ≠ ⟨.black, .king⟩ := by show (if _ then _ else _) ≠ _; split <;> decide
  refine ⟨_, pawn_move (p := ⟨m.board K k X, .black, none⟩) (s := s) (t := t) (x := x) lt (by rw [get_board]; exact man_B f ap pawn) ?_ (Or.inl ⟨one, by rw [get_board]; exact man_of_free tK tk occ tX⟩) ?_⟩
  · simp only [Position.arrive, r7, or_false]
    by_cases r0 : t.rank = 0
    · rw [ite_eq_left r0]; exact List.mem_map.2 ⟨.queen, by decide, by simp only [x, r0, ite_true]⟩
    · rw [ite_eq_right r0]; simp only [x, r0, ite_false, List.mem_singleton]
  · refine safe_black (m := m) (K := K) (X := X) (t := k) (fun u hu => ?_) (fun u y hu side => white_after hu xs side) f.far g r
    rw [get_go, get_board] at hu; clear_value x; unfold man third at hu; grind

theorem check_clock {p : Position} (lt : c < 100) (h : p.board.inCheck p.turn = true) : Game.check (⟨p, c⟩ : Clocked) = true := by
  show (p.board.inCheck p.turn && (decide (c < 100) || p.moves.isEmpty)) = true
  rw [h]; simp [lt]

/-! ## The word for a pair of king squares -/

theorem hitAt_eq {hit : Words} (hh : m.queen = true → ∀ K t, hit[idx K t] = hitsOf true m.occ K t) : hitAt m.queen hit K t = hitsOf m.queen m.occ K t := by
  unfold hitAt
  cases q : m.queen with
  | true => simp only [ite_true]; exact hh q K t
  | false => simp [hitsOf]

/-- Every bit of `outB` is a win, if White has an answer to every step of Black's king inside the structure, too. -/
theorem outB_win (T : memo.True) (ap : m.Apart) (lt : c < 100) {hit : Words} (hh : m.queen = true → ∀ K t, hit[idx K t] = hitsOf true m.occ K t)
    (h : mem (outWordB memo m hit)[idx K k] X = true)
    (inner : ∀ t ∈ around.filterMap k.step, t ≠ K → mem m.occ t = false → mem (guard m) t = false → t ∉ around.filterMap K.step → mem (hitsOf m.queen m.occ K t) X = false →
      (t ≠ X → WinW m K t X (c + 1)) ∧ (t = X → WinW m K t K 0)) : WinB m K k X c := by
  simp only [outWordB, get_ofFn, kingW_idx, kingB_idx, hitAt_eq hh] at h
  split at h
  · simp at h
  rename_i no
  simp only [not_or, Bool.not_eq_true] at no
  have fits : mem (~~~(m.occ ||| single k)) X = true → m.Fits K k X := by
    intro h
    simp only [mem_not, mem_or, mem_single, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
    exact ⟨no.1, fun h => (by have a := mem_near.2 h; rw [no.2.2.2.1] at a; cases a), no.2.1, no.2.2.1, h.1, fun e => h.2 e.symm⟩
  split at h
  · -- White's men that stand still give check
    rename_i g
    obtain ⟨h, hC⟩ := mem_every h
    obtain ⟨h, hK⟩ := mem_every h
    have f := fits h
    have o : Out memo m K k X := ⟨f, no.2.2.2.2, hC, hK, fun g' => by rw [g] at g'; cases g'⟩
    refine ⟨f, o.safe, wins_of_all (by show Side.black ≠ Side.white; decide) (fun q hq => every_move T ap o inner (black_moves hq)) (Or.inr ?_)⟩
    exact check_clock lt (check_of_guard (by rw [get_board]; exact man_k f.kings) (fun s hs _ => by rw [get_board]; exact man_W f hs) (fun s hs _ => by rw [get_board]; exact man_S f ap hs) g)
  · rename_i g
    rw [Bool.not_eq_true] at g
    split at h
    · simp at h
    simp only [mem_and, Bool.and_eq_true] at h
    obtain ⟨h, alive⟩ := h
    obtain ⟨h, hP⟩ := mem_every h
    obtain ⟨h, hX⟩ := mem_every h
    obtain ⟨h, hY⟩ := mem_every h
    obtain ⟨h, hQ⟩ := mem_every h
    obtain ⟨h, hC⟩ := mem_every h
    obtain ⟨h, hK⟩ := mem_every h
    have f := fits h
    have o : Out memo m K k X := ⟨f, no.2.2.2.2, hC, hK, fun _ => ⟨hP, hX, hY, hQ⟩⟩
    refine ⟨f, o.safe, wins_of_all (by show Side.black ≠ Side.white; decide) (fun q hq => every_move T ap o inner (black_moves hq)) ?_⟩
    rcases mem_freeP alive with alive | ⟨t, ht, tK, tk, tX, r⟩
    · rcases mem_freeK alive with alive | ⟨t, ht, bad, r⟩
      · right
        refine check_clock lt (check_of (by rw [get_board]; exact man_k f.kings) (by rw [get_board]; exact man_third f (hits_ne alive)) rfl (hits_attacks alive fun u h1 h2 h3 h4 => ?_))
        rw [get_board]; exact man_of_free h2 h3 h1 h4
      · left
        rw [get_nbrs] at ht
        simp only [mem_or, Bool.or_eq_false_iff] at bad
        obtain ⟨q, hq⟩ := king_free (c := c) lt ht bad.1.1 bad.1.2 (fun h => by have a := mem_near.2 h; rw [bad.2] at a; cases a) r f
        intro e; rw [e] at hq; cases hq
    · left
      obtain ⟨s, hs, e⟩ := List.mem_filterMap.1 ht
      rw [mem_squares] at hs
      obtain ⟨one, free⟩ := Option.filter_eq_some_iff.1 e
      obtain ⟨q, hq⟩ := pawn_free (c := c) lt hs one (by simpa using free) tK tk tX g r f ap
      intro e; rw [e] at hq; cases hq

end

end Solve
