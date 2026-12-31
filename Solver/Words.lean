import Proof.Mirror

/-!
# Sets of squares as 64-bit words

A set of squares is a word: square `s` is in it if bit `s` is 1. So the computer can look at all 64 squares at once.
This file says what the operations on words mean for the sets.
-/

namespace Solve

/-- The set with only `s` in it. -/
@[inline] def single (s : Square) : UInt64 := 1 <<< s.val.toUInt64

/-- Is `s` in the set? -/
@[inline] def mem (b : UInt64) (s : Square) : Bool := (b >>> s.val.toUInt64) &&& 1 != 0

/-- All squares. -/
def all : UInt64 := ~~~0

theorem toNat_square (s : Square) : (s.val.toUInt64).toNat = s.val := by
  have : s.val < 64 := s.isLt
  simp [Nat.toUInt64]; omega

theorem mem_testBit (b : UInt64) (s : Square) : mem b s = b.toNat.testBit s.val := by
  have h : ((b >>> s.val.toUInt64) &&& 1).toNat = 1 &&& (b.toNat >>> s.val) := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, toNat_square, Nat.mod_eq_of_lt s.isLt, Nat.and_comm]; rfl
  unfold mem Nat.testBit
  rw [← h, Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, ne_eq, ne_eq, ← UInt64.toNat_inj]; rfl

@[simp] theorem mem_or (a b : UInt64) (s : Square) : mem (a ||| b) s = (mem a s || mem b s) := by
  simp only [mem_testBit, UInt64.toNat_or, Nat.testBit_or]

@[simp] theorem mem_and (a b : UInt64) (s : Square) : mem (a &&& b) s = (mem a s && mem b s) := by
  simp only [mem_testBit, UInt64.toNat_and, Nat.testBit_and]

@[simp] theorem mem_not (a : UInt64) (s : Square) : mem (~~~a) s = !mem a s := by
  simp only [mem_testBit]
  rw [← UInt64.toNat_toBitVec, ← UInt64.toNat_toBitVec, UInt64.toBitVec_not]
  show (~~~a.toBitVec).getLsbD s.val = !a.toBitVec.getLsbD s.val
  rw [BitVec.getLsbD_not]; simp

@[simp] theorem mem_zero (s : Square) : mem 0 s = false := by simp [mem_testBit]
@[simp] theorem mem_all (s : Square) : mem all s = true := by rw [all, mem_not, mem_zero]; rfl

@[simp] theorem mem_single (s t : Square) : mem (single s) t = decide (s = t) := by
  rw [mem_testBit, single, UInt64.toNat_shiftLeft, toNat_square, Nat.mod_eq_of_lt s.isLt]
  simp only [UInt64.toNat_one, Nat.shiftLeft_eq, Nat.one_mul]
  rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) s.isLt), Nat.testBit_two_pow]
  simp [Fin.ext_iff]

theorem mem_ite (c : Prop) [Decidable c] (a b : UInt64) (s : Square) : mem (if c then a else b) s = if c then mem a s else mem b s := by
  split <;> rfl

/-- Shifting moves every man of the set by `n` squares; what falls off the end is gone. -/
theorem mem_shiftLeft {b : UInt64} {n : UInt64} (hn : n.toNat < 64) {s : Square} (h : mem (b <<< n) s = true) :
    ∃ t : Square, t.val + n.toNat = s.val ∧ mem b t = true := by
  rw [mem_testBit, UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt hn, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨⟨s.val - n.toNat, by omega⟩, by simp; omega, ?_⟩
  rw [mem_testBit]; exact h.2.2

theorem mem_shiftRight {b : UInt64} {n : UInt64} (hn : n.toNat < 64) {s : Square} (h : mem (b >>> n) s = true) :
    ∃ t : Square, s.val + n.toNat = t.val ∧ mem b t = true := by
  rw [mem_testBit, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hn, Nat.testBit_shiftRight] at h
  have lt : n.toNat + s.val < 64 := by
    apply Classical.byContradiction; intro ge
    have big : 2 ^ 64 ≤ 2 ^ (n.toNat + s.val) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.toNat_lt big)] at h; cases h
  exact ⟨⟨n.toNat + s.val, lt⟩, by simp; omega, by rw [mem_testBit]; exact h⟩

/-- The squares of a set, one by one. -/
def squares (b : UInt64) : List Square := Square.all.filter (mem b)

@[simp] theorem mem_squares {b : UInt64} {s : Square} : s ∈ squares b ↔ mem b s = true := by
  simp [squares, Square.mem_all]

/-- All sets `f s` together, for the `s` in the list. -/
@[specialize] def gather {α : Type} (f : α → UInt64) (l : List α) : UInt64 := l.foldl (fun b s => b ||| f s) 0

theorem mem_foldl_or {α : Type} (f : α → UInt64) (t : Square) : ∀ (l : List α) (b : UInt64),
    mem (l.foldl (fun b s => b ||| f s) b) t = true ↔ mem b t = true ∨ ∃ s ∈ l, mem (f s) t = true
  | [], b => by simp
  | a :: l, b => by
    rw [List.foldl_cons, mem_foldl_or f t l, mem_or, Bool.or_eq_true]
    simp only [List.mem_cons, exists_eq_or_imp, or_assoc]

@[simp] theorem mem_gather {α : Type} {f : α → UInt64} {l : List α} {t : Square} : mem (gather f l) t = true ↔ ∃ s ∈ l, mem (f s) t = true := by
  rw [gather, mem_foldl_or]; simp

/-- The squares with the property `P`. -/
def collect (P : Square → Bool) : UInt64 := gather single (Square.all.filter P)

@[simp] theorem mem_collect (P : Square → Bool) (s : Square) : mem (collect P) s = P s := by
  rw [Bool.eq_iff_iff, collect, mem_gather]
  constructor
  · rintro ⟨t, ht, e⟩
    simp only [mem_single, decide_eq_true_eq] at e; subst e
    exact (List.mem_filter.1 ht).2
  · intro h; exact ⟨s, List.mem_filter.2 ⟨Square.mem_all s, h⟩, by simp⟩

end Solve
