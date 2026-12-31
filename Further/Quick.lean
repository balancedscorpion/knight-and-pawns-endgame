import Solver.Words

/-!
# Two quick ways

`squares` looks at all 64 squares, and `Square.step` counts with positive and negative numbers of any size. That's easy to understand, but slow.
Here is a quicker way for both, and the proof that nothing changes. (`@[csimp]`: whatever is compiled after this file uses the quick way.)
-/

namespace Solve

/-- The squares of a set, beginning with the last one. -/
def squaresFrom : Nat → UInt64 → List Square → List Square
  | 0, _, l => l
  | n + 1, b, l => if b = 0 then l else
    let s : Square := ⟨b.log2.toNat % 64, Nat.mod_lt _ (by decide)⟩
    squaresFrom n (b &&& ~~~single s) (s :: l)

def squaresQuick (b : UInt64) : List Square := squaresFrom 64 b []

theorem sorted_ext : ∀ {a b : List Square}, a.Pairwise (· < ·) → b.Pairwise (· < ·) → (∀ s, s ∈ a ↔ s ∈ b) → a = b
  | [], [], _, _, _ => rfl
  | [], y :: b, _, _, h => absurd ((h y).2 (by simp)) (by simp)
  | x :: a, [], _, _, h => absurd ((h x).1 (by simp)) (by simp)
  | x :: a, y :: b, ha, hb, h => by
    rw [List.pairwise_cons] at ha hb
    have e : x = y := by
      rcases List.mem_cons.1 ((h x).1 (by simp)) with e | hx
      · exact e
      · rcases List.mem_cons.1 ((h y).2 (by simp)) with e | hy
        · exact e.symm
        · exact absurd (Fin.lt_trans (ha.1 y hy) (hb.1 x hx)) (Fin.lt_irrefl _)
    subst e
    congr 1
    refine sorted_ext ha.2 hb.2 fun s => ⟨fun hs => ?_, fun hs => ?_⟩
    · rcases List.mem_cons.1 ((h s).1 (List.mem_cons_of_mem _ hs)) with e | h'
      · subst e; exact absurd (ha.1 s hs) (Fin.lt_irrefl _)
      · exact h'
    · rcases List.mem_cons.1 ((h s).2 (List.mem_cons_of_mem _ hs)) with e | h'
      · subst e; exact absurd (hb.1 s hs) (Fin.lt_irrefl _)
      · exact h'

theorem squaresFrom_spec : ∀ (n : Nat) (b : UInt64) (l : List Square), b.toNat < 2 ^ n → l.Pairwise (· < ·) → (∀ s ∈ l, ∀ t, mem b t = true → t < s) →
    (squaresFrom n b l).Pairwise (· < ·) ∧ ∀ s, s ∈ squaresFrom n b l ↔ s ∈ l ∨ mem b s = true
  | 0, b, l, hb, hl, _ => by
    have : b = 0 := UInt64.toNat_inj.1 (by simpa using hb)
    subst this; simp [squaresFrom, hl]
  | n + 1, b, l, hb, hl, h => by
    rw [squaresFrom]
    by_cases b0 : b = 0
    · subst b0; simp [hl]
    · rw [ite_eq_right b0]
      have ne : b.toNat ≠ 0 := fun e => b0 (UInt64.toNat_inj.1 (by simpa using e))
      have lt64 : b.toNat.log2 < 64 := (Nat.log2_lt ne).2 b.toNat_lt
      have e : (⟨b.log2.toNat % 64, Nat.mod_lt _ (by decide)⟩ : Square) = ⟨b.toNat.log2, lt64⟩ := Fin.ext (by
        have : b.log2.toNat = b.toNat.log2 := rfl
        show b.log2.toNat % 64 = _; rw [this, Nat.mod_eq_of_lt lt64])
      show (squaresFrom n (b &&& ~~~single ⟨b.log2.toNat % 64, _⟩) (⟨b.log2.toNat % 64, _⟩ :: l)).Pairwise (· < ·) ∧ _
      rw [e]
      generalize hs : (⟨b.toNat.log2, lt64⟩ : Square) = s
      have sv : s.val = b.toNat.log2 := by rw [← hs]
      have top : b.toNat < 2 ^ (s.val + 1) := by rw [sv]; exact Nat.lt_log2_self
      have on : mem b s = true := by
        rw [mem_testBit]
        have low : 2 ^ s.val ≤ b.toNat := by rw [sv]; exact Nat.log2_self_le ne
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
        have : b.toNat / 2 ^ s.val = 1 := by
          apply Nat.div_eq_of_lt_le
          · omega
          · rw [Nat.pow_succ] at top; omega
        rw [this]
      have below : ∀ t, mem b t = true → t ≠ s → t < s := by
        intro t ht ne'
        rw [mem_testBit] at ht
        have : t.val < s.val + 1 := by
          apply Classical.byContradiction; intro ge
          rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le top (Nat.pow_le_pow_right (by decide) (by omega)))] at ht; cases ht
        have : t.val ≠ s.val := fun e => ne' (Fin.ext e)
        show t.val < s.val; omega
      have rest : ∀ t, mem (b &&& ~~~single s) t = true ↔ mem b t = true ∧ t ≠ s := by
        intro t; simp only [mem_and, mem_not, mem_single, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
        exact ⟨fun h => ⟨h.1, fun e => h.2 e.symm⟩, fun h => ⟨h.1, fun e => h.2 e.symm⟩⟩
      have small : (b &&& ~~~single s).toNat < 2 ^ n := by
        have sn : s.val ≤ n := by
          have := (Nat.log2_lt ne).2 hb; rw [← sv] at this; omega
        refine Nat.lt_of_lt_of_le (Nat.lt_pow_two_of_testBit _ fun i hi => ?_) (Nat.pow_le_pow_right (by decide) sn)
        by_cases h64 : i < 64
        · cases ht : (b &&& ~~~single s).toNat.testBit i with
          | false => rfl
          | true =>
            have := (rest ⟨i, h64⟩).1 (by rw [mem_testBit]; exact ht)
            have := below _ this.1 this.2
            have : i < s.val := this
            omega
        · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt64.toNat_lt _) (Nat.pow_le_pow_right (by decide) (by omega)))
      obtain ⟨p, q⟩ := squaresFrom_spec n (b &&& ~~~single s) (s :: l) small (List.pairwise_cons.2 ⟨fun t ht => h t ht s on, hl⟩) (by
        intro u hu t ht
        obtain ⟨h1, h2⟩ := (rest t).1 ht
        rcases List.mem_cons.1 hu with rfl | hu
        · exact below t h1 h2
        · exact h u hu t h1)
      refine ⟨p, fun t => (q t).trans ?_⟩
      rw [List.mem_cons, rest]
      constructor
      · rintro ((rfl | h) | h)
        · exact Or.inr on
        · exact Or.inl h
        · exact Or.inr h.1
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · by_cases e : t = s
          · exact Or.inl (Or.inl e)
          · exact Or.inr ⟨h, e⟩

@[csimp] theorem squares_quick : @squares = @squaresQuick := by
  funext b
  obtain ⟨p, q⟩ := squaresFrom_spec 64 b [] b.toNat_lt List.Pairwise.nil (by simp)
  refine sorted_ext (List.Pairwise.filter _ ?_) p fun s => ?_
  · exact List.pairwise_iff_getElem.2 fun i j hi hj h => by simpa [Square.all] using h
  · rw [mem_squares]; exact ((q s).trans (by simp)).symm

/-- One step, with small numbers only. -/
def stepQuick (s : Square) : Int × Int → Option Square
  | (.ofNat f, .ofNat r) => if h : s.val % 8 + f < 8 ∧ s.val / 8 + r < 8 then some ⟨8 * (s.val / 8 + r) + (s.val % 8 + f), by omega⟩ else none
  | (.ofNat f, .negSucc r) => if h : s.val % 8 + f < 8 ∧ r + 1 ≤ s.val / 8 then some ⟨8 * (s.val / 8 - (r + 1)) + (s.val % 8 + f), by omega⟩ else none
  | (.negSucc f, .ofNat r) => if h : f + 1 ≤ s.val % 8 ∧ s.val / 8 + r < 8 then some ⟨8 * (s.val / 8 + r) + (s.val % 8 - (f + 1)), by omega⟩ else none
  | (.negSucc f, .negSucc r) => if h : f + 1 ≤ s.val % 8 ∧ r + 1 ≤ s.val / 8 then some ⟨8 * (s.val / 8 - (r + 1)) + (s.val % 8 - (f + 1)), by omega⟩ else none

theorem step_some {s : Square} {f r : Int} {t : Square} (h : 0 ≤ ((s.val % 8 : Nat) : Int) + f ∧ ((s.val % 8 : Nat) : Int) + f < 8 ∧ 0 ≤ ((s.val / 8 : Nat) : Int) + r ∧ ((s.val / 8 : Nat) : Int) + r < 8)
    (e : (8 * (((s.val / 8 : Nat) : Int) + r) + (((s.val % 8 : Nat) : Int) + f)).toNat = t.val) : s.step (f, r) = some t :=
  (dite_eq_left h).trans (congrArg some (Fin.ext e))

theorem step_none {s : Square} {f r : Int} (h : ¬ (0 ≤ ((s.val % 8 : Nat) : Int) + f ∧ ((s.val % 8 : Nat) : Int) + f < 8 ∧ 0 ≤ ((s.val / 8 : Nat) : Int) + r ∧ ((s.val / 8 : Nat) : Int) + r < 8)) :
    s.step (f, r) = none := dite_eq_right h

@[csimp] theorem step_quick : @Square.step = @stepQuick := by
  funext s d
  have := s.isLt
  obtain ⟨f | f, r | r⟩ := d <;> simp only [stepQuick] <;> split <;> rename_i h
  all_goals first
    | exact step_none (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega)
    | exact step_some (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega) (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega)

end Solve
