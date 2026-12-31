import Solver.Setup

/-! # Boards after a move, and when a king is attacked on them -/

namespace Solve

open Men

set_option linter.unusedSimpArgs false

theorem mem_occ {m : Men} {s : Square} : mem m.occ s = (mem m.W s || mem m.B s || mem m.S s) := by simp [occ]

theorem mem_without {m : Men} {t s : Square} :
    mem (m.without t).W s = (mem m.W s && !decide (t = s)) ∧ mem (m.without t).B s = (mem m.B s && !decide (t = s)) ∧
    mem (m.without t).S s = (mem m.S s && !decide (t = s)) := by simp [without]
@[simp] theorem without_queen {m : Men} {t : Square} : (m.without t).queen = m.queen := rfl

theorem mem_moveW {m : Men} {t s u : Square} : mem (m.moveW s t).W u = (mem m.W u && !decide (s = u) || decide (t = u)) := by simp [moveW]
@[simp] theorem moveW_B {m : Men} {s t : Square} : (m.moveW s t).B = m.B := rfl
@[simp] theorem moveW_S {m : Men} {s t : Square} : (m.moveW s t).S = m.S := rfl
@[simp] theorem moveW_queen {m : Men} {s t : Square} : (m.moveW s t).queen = m.queen := rfl

theorem mem_moveB {m : Men} {t s u : Square} : mem (m.moveB s t).B u = (mem m.B u && !decide (s = u) || decide (t = u)) := by simp [moveB]
@[simp] theorem moveB_W {m : Men} {s t : Square} : (m.moveB s t).W = m.W := rfl
@[simp] theorem moveB_S {m : Men} {s t : Square} : (m.moveB s t).S = m.S := rfl
@[simp] theorem moveB_queen {m : Men} {s t : Square} : (m.moveB s t).queen = m.queen := rfl

/-- The man on `s` goes to `t` and is `x` there. -/
def go (b : Board) (s t : Square) (x : Man) : Board := (b.set s none).set t (some x)

theorem get_go (b : Board) (s t u : Square) (x : Man) : (go b s t x)[u] = if t = u then some x else if s = u then none else b[u] := by
  rw [go, Board.get_set, Board.get_set]

theorem third_side (m : Men) : m.third.side = .white := rfl
theorem third_kind (m : Men) : m.third.kind = if m.queen then .queen else .knight := rfl

/-! ## Boards -/

section
variable {m : Men} {K k X : Square}

theorem board_kingB (f : m.Fits K k X) {t : Square} (hK : t ≠ K) :
    go (m.board K k X) k t ⟨.black, .king⟩ = m.board K t X := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := f
  apply Board.ext_squares; intro u
  rw [get_go, get_board, get_board]; simp only [mem_occ, man] at *; grind

theorem board_kingB_third (f : m.Fits K k X) (hX : X ≠ K) : go (m.board K k X) k X ⟨.black, .king⟩ = m.board K X K := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := f
  apply Board.ext_squares; intro u
  rw [get_go, get_board, get_board]; simp only [mem_occ, man] at *; grind

theorem board_kingB_takes (f : m.Fits K k X) {t : Square} (ht : mem m.occ t = true) : go (m.board K k X) k t ⟨.black, .king⟩ = (m.without t).board K t X := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := f
  apply Board.ext_squares; intro u
  rw [get_go, get_board, get_board]; simp only [mem_occ, man, mem_without, third, without_queen, moveW_B, moveW_S, moveW_queen, moveB_W, moveB_S, moveB_queen] at *; grind

theorem board_kingW (f : m.Fits K k X) {t : Square} :
    go (m.board K k X) K t ⟨.white, .king⟩ = m.board t k (if X = K then t else X) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := f
  apply Board.ext_squares; intro u
  rw [get_go, get_board, get_board]; simp only [mem_occ, man] at *; grind

theorem board_kingW_takes (f : m.Fits K k X) {t : Square} :
    go (m.board K k X) K t ⟨.white, .king⟩ = (m.without t).board t k (if X = K then t else X) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := f
  apply Board.ext_squares; intro u
  rw [get_go, get_board, get_board]; simp only [mem_occ, man, mem_without, third, without_queen, moveW_B, moveW_S, moveW_queen, moveB_W, moveB_S, moveB_queen] at *; grind

theorem board_third (f : m.Fits K k X) (hX : X ≠ K) {t : Square} (hK : t ≠ K) (hk : t ≠ k) (ht : mem m.occ t = false) :
    go (m.board K k X) X t m.third = m.board K k t := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := f
  apply Board.ext_squares; intro u
  rw [get_go, get_board, get_board]; simp only [mem_occ, man] at *; grind

theorem board_third_takes (f : m.Fits K k X) (hX : X ≠ K) {t : Square} (ht : mem m.occ t = true) :
    go (m.board K k X) X t m.third = (m.without t).board K k t := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := f
  apply Board.ext_squares; intro u
  rw [get_go, get_board, get_board]; simp only [mem_occ, man, mem_without, third, without_queen, moveW_B, moveW_S, moveW_queen, moveB_W, moveB_S, moveB_queen] at *; grind

theorem board_pawnB (f : m.Fits K k X) (ap : m.Apart) {s t : Square} (hs : mem m.B s = true) (hK : t ≠ K) (hk : t ≠ k) (ht : mem m.occ t = false) :
    go (m.board K k X) s t ⟨.black, .pawn⟩ = (m.moveB s t).board K k X := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := f
  apply Board.ext_squares; intro u
  have a := ap u; have b := ap s
  rw [get_go, get_board, get_board]; simp only [mem_occ, man, mem_moveB, third, without_queen, moveW_B, moveW_S, moveW_queen, moveB_W, moveB_S, moveB_queen] at *; grind

theorem board_pawnB_third (f : m.Fits K k X) (ap : m.Apart) (hX : X ≠ K) {s : Square} (hs : mem m.B s = true) :
    go (m.board K k X) s X ⟨.black, .pawn⟩ = (m.moveB s X).board K k K := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := f
  apply Board.ext_squares; intro u
  have a := ap u; have b := ap s
  rw [get_go, get_board, get_board]; simp only [mem_occ, man, mem_moveB, third, without_queen, moveW_B, moveW_S, moveW_queen, moveB_W, moveB_S, moveB_queen] at *; grind

theorem board_pawnB_takes (f : m.Fits K k X) (ap : m.Apart) {s t : Square} (hs : mem m.B s = true) (ht : mem m.W t = true ∨ mem m.S t = true) :
    go (m.board K k X) s t ⟨.black, .pawn⟩ = ((m.without t).moveB s t).board K k X := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := f
  apply Board.ext_squares; intro u
  have a := ap u; have b := ap s; have c := ap t
  rw [get_go, get_board, get_board]; simp only [mem_occ, man, mem_moveB, mem_without, third, without_queen, moveW_B, moveW_S, moveW_queen, moveB_W, moveB_S, moveB_queen] at *; grind

theorem board_pawnW (f : m.Fits K k X) (ap : m.Apart) {s t : Square} (hs : mem m.W s = true) (hK : t ≠ K) (hk : t ≠ k) :
    go (m.board K k X) s t ⟨.white, .pawn⟩ = (m.moveW s t).board K k X := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := f
  apply Board.ext_squares; intro u
  have a := ap u; have b := ap s
  rw [get_go, get_board, get_board]; simp only [mem_occ, man, mem_moveW, third, without_queen, moveW_B, moveW_S, moveW_queen, moveB_W, moveB_S, moveB_queen] at *; grind

theorem board_pawnW_takes (f : m.Fits K k X) (ap : m.Apart) {s t : Square} (hs : mem m.W s = true) (ht : mem m.B t = true) :
    go (m.board K k X) s t ⟨.white, .pawn⟩ = ((m.without t).moveW s t).board K k X := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := f
  apply Board.ext_squares; intro u
  have a := ap u; have b := ap s; have c := ap t
  rw [get_go, get_board, get_board]; simp only [mem_occ, man, mem_moveW, mem_without, third, without_queen, moveW_B, moveW_S, moveW_queen, moveB_W, moveB_S, moveB_queen] at *; grind

/-- A white pawn becomes a queen, who is the third man from now on. The knight on `X`, if there is one, stands still from now on. -/
theorem board_queen (f : m.Fits K k X) (ap : m.Apart) (kn : m.queen = false) (no : m.S = 0) {s t : Square} (hs : mem m.W s = true) (hK : t ≠ K) (hk : t ≠ k) (ht : mem m.occ t = false) (hX : t ≠ X) :
    go (m.board K k X) s t ⟨.white, .queen⟩ = ({ m.without s with S := if X = K then 0 else single X, queen := true } : Men).board K k t := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := f
  apply Board.ext_squares; intro u
  have a := ap u; have b := ap s
  rw [get_go, get_board, get_board]; simp only [mem_occ, man, mem_without, third, without_queen, moveW_B, moveW_S, moveW_queen, moveB_W, moveB_S, moveB_queen, kn, no, mem_zero, mem_ite, mem_single] at *; grind

end

/-! ## Attacks -/

theorem attacked_iff {b : Board} {c : Side} {t : Square} : b.attacked c t = true ↔ ∃ s x, b[s] = some x ∧ x.side = c ∧ t ∈ b.attacks x s := by
  simp only [Board.attacked, List.any_eq_true]
  constructor
  · rintro ⟨s, _, h⟩
    split at h
    · cases h
    · rename_i x hx
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
      exact ⟨s, x, hx, h.1, h.2⟩
  · rintro ⟨s, x, hx, hc, ht⟩
    exact ⟨s, Square.mem_all s, by rw [hx]; simp only [hc, decide_true, Bool.true_and, List.contains_iff_mem]; exact ht⟩

theorem inCheck_iff {b : Board} {c : Side} : b.inCheck c = true ↔ ∃ s, b[s] = some ⟨c, .king⟩ ∧ b.attacked c.other s = true := by
  simp only [Board.inCheck, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨s, _, h⟩ => ⟨s, h⟩, fun ⟨s, h⟩ => ⟨s, Square.mem_all s, h⟩⟩

theorem check_of {b : Board} {s t : Square} {x : Man} (king : b[t] = some ⟨.black, .king⟩) (hs : b[s] = some x) (side : x.side = .white) (h : t ∈ b.attacks x s) :
    b.inCheck .black = true := inCheck_iff.2 ⟨t, king, attacked_iff.2 ⟨s, x, hs, side, h⟩⟩

/-- White's men that stand still attack these squares. -/
def guard (m : Men) : UInt64 := gather (fun s => hitW[s]) (squares m.W) ||| gather (fun s => leap[s]) (squares m.S)
/-- Black's pawns attack these squares. -/
def threat (m : Men) : UInt64 := gather (fun s => hitB[s]) (squares m.B)

theorem mem_guard {m : Men} {t : Square} : mem (guard m) t = true ↔
    (∃ s, mem m.W s = true ∧ t ∈ [((-1 : Int), (1 : Int)), (1, 1)].filterMap s.step) ∨ (∃ s, mem m.S s = true ∧ t ∈ leaps.filterMap s.step) := by
  simp only [guard, mem_or, Bool.or_eq_true, mem_gather, mem_squares, mem_hitW, mem_leap]

theorem mem_threat {m : Men} {t : Square} : mem (threat m) t = true ↔ ∃ s, mem m.B s = true ∧ t ∈ [((-1 : Int), (-1 : Int)), (1, -1)].filterMap s.step := by
  simp only [threat, mem_gather, mem_squares, mem_hitB]

theorem check_of_guard {b : Board} {m : Men} {t : Square} (king : b[t] = some ⟨.black, .king⟩)
    (hW : ∀ s, mem m.W s = true → s ≠ t → b[s] = some ⟨.white, .pawn⟩) (hS : ∀ s, mem m.S s = true → s ≠ t → b[s] = some ⟨.white, .knight⟩)
    (h : mem (guard m) t = true) : b.inCheck .black = true := by
  rcases mem_guard.1 h with ⟨s, hs, ht⟩ | ⟨s, hs, ht⟩
  · refine check_of king (hW s hs ?_) rfl ht
    rintro rfl
    obtain ⟨⟨x, y⟩, hd, e⟩ := List.mem_filterMap.1 ht
    rw [step_iff] at e; simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hd; simp only at e; omega
  · refine check_of king (hS s hs ?_) rfl ht
    rintro rfl
    obtain ⟨⟨x, y⟩, hd, e⟩ := List.mem_filterMap.1 ht
    rw [step_iff] at e; simp only [leaps, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hd; simp only at e; omega

/-- From where the third man attacks `t`. `occ` is what stands in his way, besides White's king. -/
@[inline] def hitsOf (queen : Bool) (occ : UInt64) (K t : Square) : UInt64 :=
  if queen then rays (occ ||| single K ||| single t) t else leap[t] &&& ~~~single K

theorem hits_attacks {m : Men} {b : Board} {occ : UInt64} {K X t : Square} (h : mem (hitsOf m.queen occ K t) X = true)
    (free : ∀ u, mem occ u = false → u ≠ K → u ≠ t → u ≠ X → b[u] = none) : t ∈ b.attacks m.third X := by
  unfold hitsOf at h; unfold Men.third
  cases hq : m.queen with
  | true =>
    simp only [hq, ite_true] at h ⊢
    refine rays_attacks (fun u hu ne => ?_) h
    simp only [mem_or, mem_single, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hu
    exact free u hu.1.1 (fun e => hu.1.2 e.symm) (fun e => hu.2 e.symm) ne
  | false =>
    simp only [hq, Bool.false_eq_true, ite_false, mem_and, Bool.and_eq_true] at h ⊢
    exact leap_symm (mem_leap.1 h.1)

/-- If the third man is gone (`X = K`), he doesn't attack anything. -/
theorem hits_ne {queen : Bool} {occ : UInt64} {K X t : Square} (h : mem (hitsOf queen occ K t) X = true) : X ≠ K := by
  unfold hitsOf at h
  cases queen with
  | true =>
    simp only [ite_true] at h
    have := slides_not_occ h
    simp only [mem_or, mem_single, Bool.or_eq_false_iff, decide_eq_false_iff_not] at this
    exact fun e => this.1.2 e.symm
  | false =>
    simp only [Bool.false_eq_true, ite_false, mem_and, mem_not, mem_single, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact fun e => h.2 e.symm

/-- The squares from which the third man might attack `t`, whatever stands in his way. -/
@[inline] def reach (queen : Bool) (t : Square) : UInt64 := if queen then lines[t] else leap[t]

theorem reach_of_attacks {m : Men} {b : Board} {X t : Square} (h : t ∈ b.attacks m.third X) : mem (reach m.queen t) X = true := by
  unfold reach; unfold Men.third at h
  cases hq : m.queen with
  | true => simp only [hq, ite_true] at h ⊢; exact lines_of_attacks h
  | false => simp only [hq, Bool.false_eq_true, ite_false] at h ⊢; exact mem_leap.2 (leap_symm h)

/-- Black's king on `t` is safe from White's men, wherever Black's stand. -/
theorem safe_black {m : Men} {K X t : Square} {b : Board} (kings : ∀ s, b[s] = some ⟨.black, .king⟩ → s = t)
    (white : ∀ s x, b[s] = some x → x.side = .white → (s = K ∧ x = ⟨.white, .king⟩) ∨ (mem m.W s = true ∧ x = ⟨.white, .pawn⟩) ∨
      (mem m.S s = true ∧ x = ⟨.white, .knight⟩) ∨ (s = X ∧ s ≠ K ∧ x = m.third))
    (far : t ∉ around.filterMap K.step) (g : mem (guard m) t = false) (r : X = K ∨ mem (reach m.queen t) X = false) : b.inCheck .black = false := by
  cases e : b.inCheck .black with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨u, hu, h⟩ := inCheck_iff.1 e
    obtain rfl := kings u hu
    obtain ⟨s, x, hs, side, h⟩ := attacked_iff.1 h
    rcases white s x hs side with ⟨rfl, rfl⟩ | ⟨h', rfl⟩ | ⟨h', rfl⟩ | ⟨rfl, ne, rfl⟩
    · exact far h
    · rw [mem_guard.2 (Or.inl ⟨s, h', h⟩)] at g; cases g
    · rw [mem_guard.2 (Or.inr ⟨s, h', h⟩)] at g; cases g
    · rcases r with r | r
      · exact ne r
      · rw [reach_of_attacks h] at r; cases r

/-- White's king isn't in check where the kings are apart and no pawn attacks him. -/
theorem safe_white {m : Men} {K k X : Square} (f : m.Fits K k X) (h : mem (threat m) K = false) : (m.board K k X).inCheck .white = false := by
  cases e : (m.board K k X).inCheck .white with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨u, hu, a⟩ := inCheck_iff.1 e
    obtain ⟨s, x, hs, side, a⟩ := attacked_iff.1 a
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := f
    rw [get_board] at hu hs
    have hu : u = K := by unfold man third at hu; grind
    subst hu
    have hs : (s = k ∧ x = ⟨.black, .king⟩) ∨ (mem m.B s = true ∧ x = ⟨.black, .pawn⟩) := by
      unfold man third at hs; simp only [Side.other] at side; grind
    rcases hs with ⟨rfl, rfl⟩ | ⟨h', rfl⟩
    · exact h2 (near_symm a)
    · rw [mem_threat.2 ⟨s, h', a⟩] at h; cases h

end Solve
