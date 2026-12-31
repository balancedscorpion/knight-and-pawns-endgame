/-!
# Won, drawn, lost: the general theorems

Nothing in this file is about chess. It is about any game for two in which the players take turns,
every position has finitely many moves, and a player who is to move, cannot, and is in check has lost.

* `WinList.forces`      a list of positions in which every line only refers to lines with a smaller number proves a win
* `HoldList.never_loses`  a list that can't be left proves that a side doesn't lose
* `exactly_one`         every position is won, lost or drawn, and only one of them
* `win_iff`, `hold_iff`   for every position there is such a list, so nothing is out of reach of this kind of proof
-/

inductive Side | white | black
  deriving DecidableEq, Repr, Inhabited

def Side.other : Side → Side
  | .white => .black
  | .black => .white

@[simp] theorem Side.other_ne (c : Side) : c.other ≠ c := by cases c <;> decide
@[simp] theorem Side.ne_other (c : Side) : c ≠ c.other := by cases c <;> decide
@[simp] theorem Side.other_other (c : Side) : c.other.other = c := by cases c <;> rfl
theorem Side.eq_other_of_ne {a c : Side} (h : a ≠ c) : a = c.other := by cases a <;> cases c <;> simp_all [Side.other]

/-- A game, as far as it matters here: who is to move, where the moves lead, and whether the side to move is in check. -/
class Game (P : Type) where
  turn  : P → Side
  moves : P → List P
  check : P → Bool

open Game
variable {P : Type} [Game P]

/-- The side to move is in check and has no move. -/
def Mated (p : P) : Prop := moves p = [] ∧ check p = true

/-- `c` can force checkmate within `n` half-moves, whatever the other side does. -/
def Forces (c : Side) : Nat → P → Prop
  | 0,     p => turn p ≠ c ∧ Mated p
  | n + 1, p => Forces c n p
      ∨ (turn p = c ∧ ∃ q ∈ moves p, Forces c n q)
      ∨ (turn p ≠ c ∧ moves p ≠ [] ∧ ∀ q ∈ moves p, Forces c n q)

/-- `c` wins: checkmate can be forced within some number of moves. -/
def Wins (c : Side) (p : P) : Prop := ∃ n, Forces c n p

/-- Neither side can force checkmate. -/
def Drawn (p : P) : Prop := ¬ Wins .white p ∧ ¬ Wins .black p

theorem Forces.succ {c : Side} {n : Nat} {p : P} (h : Forces c n p) : Forces c (n + 1) p := Or.inl h

theorem Forces.mono {c : Side} {n m : Nat} {p : P} (h : Forces c n p) (le : n ≤ m) : Forces c m p := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih.succ

/-! ## A list that proves a win -/

/-- Every position in `S` carries a number `r`. Where `c` is to move, one move leads to a position in `S` with a smaller number.
    Where the other side is to move, it is checkmated, or it has a move and every move leads to a position in `S` with a smaller number. -/
structure WinList (c : Side) (S : P → Prop) (r : P → Nat) : Prop where
  mine   : ∀ p, S p → turn p = c → ∃ q ∈ moves p, S q ∧ r q < r p
  theirs : ∀ p, S p → turn p ≠ c → Mated p ∨ (moves p ≠ [] ∧ ∀ q ∈ moves p, S q ∧ r q < r p)

/-- **Theorem 1.** In every position of such a list `c` forces checkmate, within as many half-moves as its number says. -/
theorem WinList.forces {c : Side} {S : P → Prop} {r : P → Nat} (L : WinList c S r) : ∀ n p, S p → r p ≤ n → Forces c n p := by
  intro n
  induction n with
  | zero =>
    intro p hp hn
    by_cases t : turn p = c
    · obtain ⟨q, _, _, lt⟩ := L.mine p hp t; omega
    · rcases L.theirs p hp t with m | ⟨ne, all⟩
      · exact ⟨t, m⟩
      · obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ ne
        have := (all q hq).2; omega
  | succ n ih =>
    intro p hp hn
    by_cases t : turn p = c
    · obtain ⟨q, hq, sq, lt⟩ := L.mine p hp t
      exact Or.inr (Or.inl ⟨t, q, hq, ih q sq (by omega)⟩)
    · rcases L.theirs p hp t with m | ⟨ne, all⟩
      · exact Forces.mono (n := 0) ⟨t, m⟩ (Nat.zero_le _)
      · exact Or.inr (Or.inr ⟨t, ne, fun q hq => ih q (all q hq).1 (by have := (all q hq).2; omega)⟩)

/-! ## A list that can't be left -/

/-- Where `c` is to move, `c` is stalemated or has a move that stays in `S`. Where the other side is to move, every move stays in `S`. -/
structure HoldList (c : Side) (S : P → Prop) : Prop where
  mine   : ∀ p, S p → turn p = c → (moves p = [] ∧ check p = false) ∨ ∃ q ∈ moves p, S q
  theirs : ∀ p, S p → turn p ≠ c → ∀ q ∈ moves p, S q

/-- **Theorem 2.** In no position of such a list can the other side force checkmate. -/
theorem HoldList.never_loses {c : Side} {S : P → Prop} (L : HoldList c S) : ∀ n p, S p → ¬ Forces c.other n p := by
  intro n
  induction n with
  | zero =>
    rintro p hp ⟨t, none, chk⟩
    have t : turn p = c := by have := Side.eq_other_of_ne t; simpa using this
    rcases L.mine p hp t with ⟨_, no⟩ | ⟨q, hq, _⟩
    · simp [no] at chk
    · simp [none] at hq
  | succ n ih =>
    rintro p hp (h | ⟨t, q, hq, f⟩ | ⟨t, ne, all⟩)
    · exact ih p hp h
    · exact ih q (L.theirs p hp (by simp [t]) q hq) f
    · have t : turn p = c := by have := Side.eq_other_of_ne t; simpa using this
      rcases L.mine p hp t with ⟨none, _⟩ | ⟨q, hq, sq⟩
      · exact ne none
      · exact ih q sq (all q hq)

theorem HoldList.not_wins {c : Side} {S : P → Prop} (L : HoldList c S) {p : P} (hp : S p) : ¬ Wins c.other p :=
  fun ⟨n, f⟩ => L.never_loses n p hp f

/-- Two lists that can't be left, one for each side, prove a draw. -/
theorem drawn_of_lists {S T : P → Prop} (L : HoldList .white S) (M : HoldList .black T) {p : P} (hs : S p) (ht : T p) : Drawn p :=
  ⟨M.not_wins ht, L.not_wins hs⟩

/-! ## Nothing is missed -/

theorem exists_least {Q : Nat → Prop} : ∀ n, Q n → ∃ m, Q m ∧ ∀ k, k < m → ¬ Q k := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro h
    by_cases e : ∃ k, k < n ∧ Q k
    · obtain ⟨k, lt, hk⟩ := e; exact ih k lt hk
    · exact ⟨n, h, fun k lt hk => e ⟨k, lt, hk⟩⟩

theorem Wins.least {c : Side} {p : P} : Wins c p → ∃ m, Forces c m p ∧ ∀ k, k < m → ¬ Forces c k p :=
  fun ⟨n, h⟩ => exists_least (Q := fun n => Forces c n p) n h

open Classical in
/-- The number of half-moves the win takes (0 where there is no win). -/
noncomputable def steps (c : Side) (p : P) : Nat := if h : Wins c p then h.least.choose else 0

theorem steps_spec {c : Side} {p : P} (h : Wins c p) : Forces c (steps c p) p := by
  rw [steps, dite_eq_left h]; exact h.least.choose_spec.1

theorem steps_least {c : Side} {p : P} (h : Wins c p) : ∀ k, k < steps c p → ¬ Forces c k p := by
  rw [steps, dite_eq_left h]; exact h.least.choose_spec.2

theorem steps_le {c : Side} {p : P} {n : Nat} (h : Forces c n p) : steps c p ≤ n :=
  Nat.le_of_not_lt fun lt => steps_least ⟨n, h⟩ n lt h

/-- **Theorem 3, first half.** `c` wins a position exactly if a list as in Theorem 1 contains it. -/
theorem win_iff {c : Side} {p : P} : Wins c p ↔ ∃ (S : P → Prop) (r : P → Nat), WinList c S r ∧ S p := by
  constructor
  · intro h
    refine ⟨Wins c, steps c, ⟨?_, ?_⟩, h⟩ <;> intro p hp t
    · have f := steps_spec hp
      have least := steps_least hp
      match e : steps c p with
      | 0 => rw [e] at f; exact absurd t f.1
      | n + 1 =>
        rw [e] at f least
        rcases f with f | ⟨_, q, hq, f⟩ | ⟨no, _⟩
        · exact absurd f (least n (Nat.lt_succ_self n))
        · exact ⟨q, hq, ⟨n, f⟩, Nat.lt_succ_of_le (steps_le f)⟩
        · exact absurd t no
    · have f := steps_spec hp
      have least := steps_least hp
      match e : steps c p with
      | 0 => rw [e] at f; exact Or.inl f.2
      | n + 1 =>
        rw [e] at f least
        rcases f with f | ⟨yes, _⟩ | ⟨_, ne, all⟩
        · exact absurd f (least n (Nat.lt_succ_self n))
        · exact absurd yes t
        · exact Or.inr ⟨ne, fun q hq => ⟨⟨n, all q hq⟩, Nat.lt_succ_of_le (steps_le (all q hq))⟩⟩
  · rintro ⟨S, r, L, hp⟩
    exact ⟨r p, L.forces _ p hp (Nat.le_refl _)⟩

/-- If every move leads to a win for `c`, one number of half-moves is enough for all of them. -/
theorem all_within {c : Side} : ∀ l : List P, (∀ q ∈ l, Wins c q) → ∃ n, ∀ q ∈ l, Forces c n q
  | [], _ => ⟨0, by simp⟩
  | a :: l, h => by
    obtain ⟨n, hn⟩ := h a (by simp)
    obtain ⟨m, hm⟩ := all_within l fun q hq => h q (by simp [hq])
    refine ⟨n + m, fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hn.mono (by omega)
    · exact (hm q hq).mono (by omega)

/-- **Theorem 3, second half.** `c` can avoid losing exactly if a list as in Theorem 2 contains the position. -/
theorem hold_iff {c : Side} {p : P} : ¬ Wins c.other p ↔ ∃ S : P → Prop, HoldList c S ∧ S p := by
  constructor
  · intro h
    refine ⟨fun p => ¬ Wins c.other p, ⟨?_, ?_⟩, h⟩ <;> intro p hp t
    · have t' : turn p ≠ c.other := by rw [t]; simp
      apply Classical.byContradiction
      intro no
      have no1 : ¬ (moves p = [] ∧ check p = false) := fun h => no (Or.inl h)
      have no2 : ∀ q ∈ moves p, Wins c.other q := fun q hq =>
        Classical.byContradiction fun h => no (Or.inr ⟨q, hq, h⟩)
      by_cases e : moves p = []
      · exact hp ⟨0, t', e, by cases h : check p <;> simp_all⟩
      · obtain ⟨n, all⟩ := all_within _ no2
        exact hp ⟨n + 1, Or.inr (Or.inr ⟨t', e, all⟩)⟩
    · intro q hq ⟨n, f⟩
      exact hp ⟨n + 1, Or.inr (Or.inl ⟨Side.eq_other_of_ne t, q, hq, f⟩)⟩
  · rintro ⟨S, L, hp⟩
    exact L.not_wins hp

/-- Both sides can't win the same position. -/
theorem not_both {c : Side} : ∀ (n m : Nat) (p : P), Forces c n p → ¬ Forces c.other m p := by
  intro n
  induction n with
  | zero =>
    rintro m p ⟨t, none, chk⟩ g
    have t : turn p = c.other := Side.eq_other_of_ne t
    induction m with
    | zero => exact g.1 t
    | succ m ih =>
      rcases g with g | ⟨_, q, hq, _⟩ | ⟨no, _⟩
      · exact ih g
      · simp [none] at hq
      · exact no t
  | succ n ih =>
    rintro m p (h | ⟨t, q, hq, f⟩ | ⟨t, ne, all⟩) g
    · exact ih m p h g
    · induction m with
      | zero => simp [g.2.1] at hq
      | succ m ihm =>
        rcases g with g | ⟨no, _⟩ | ⟨_, _, all⟩
        · exact ihm g
        · simp [t] at no
        · exact ih m q f (all q hq)
    · have t : turn p = c.other := Side.eq_other_of_ne t
      induction m with
      | zero => exact g.1 t
      | succ m ihm =>
        rcases g with g | ⟨_, q, hq, g⟩ | ⟨no, _⟩
        · exact ihm g
        · exact ih m q (all q hq) g
        · exact no t

/-- **Theorem 4.** Every position is exactly one of three: won for White, won for Black, drawn. -/
theorem exactly_one (p : P) :
    (Wins .white p ∧ ¬ Wins .black p ∧ ¬ Drawn p) ∨
    (¬ Wins .white p ∧ Wins .black p ∧ ¬ Drawn p) ∨
    (¬ Wins .white p ∧ ¬ Wins .black p ∧ Drawn p) := by
  by_cases w : Wins Side.white p <;> by_cases b : Wins Side.black p
  · obtain ⟨n, f⟩ := w; obtain ⟨m, g⟩ := b
    exact absurd g (not_both n m p f)
  · exact Or.inl ⟨w, b, fun d => d.1 w⟩
  · exact Or.inr (Or.inl ⟨w, b, fun d => d.2 b⟩)
  · exact Or.inr (Or.inr ⟨w, b, w, b⟩)
