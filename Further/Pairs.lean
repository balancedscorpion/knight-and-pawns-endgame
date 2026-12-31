import Further.Swift

/-!
# The quick check for two white men

A table where White has two men has 64 · 64 · 64 · 64 rows for each side. `Shelf.fineBlock` looks up every word on its own, and each time it looks for the table first.
`Shelf.swiftBlock` does that once for each square of White's king. What it accepts, `fineBlock` accepts, too (`swiftBlock_fine`).
-/

namespace Solve

open Scene

/-- Does `f` hold for the first `n` squares? -/
@[specialize] def upto (f : Square → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => (if h : n < 64 then f ⟨n, h⟩ else true) && upto f n

theorem upto_true {f : Square → Bool} : ∀ {n : Nat}, upto f n = true → ∀ s : Square, s.val < n → f s = true
  | 0, _, s, hs => absurd hs (Nat.not_lt_zero _)
  | n + 1, h, s, hs => by
    rw [upto, Bool.and_eq_true] at h
    by_cases e : s.val = n
    · subst e; have := h.1; rw [dite_eq_left s.isLt] at this; exact this
    · exact upto_true h.2 s (by omega)

/-- The words for one square of White's king. `kind`: 0 there is no table, 1 it is a small one, 2 it is whole. -/
structure Slab where
  kind : Nat
  a : ByteArray
  deriving Inhabited

/-- `i` stands for Black's king and White's first man. -/
@[inline] def Slab.get (r : Slab) (i : Nat) (Y : Square) : UInt64 :=
  if r.kind = 2 then rd8 r.a (i * 64 + Y.val) else if r.kind = 0 then 0 else rdSmall r.a i Y

def slab (d : Option Duo) (f : Duo → Array ByteArray) (K : Square) : Slab := match d with
  | none => ⟨0, .empty⟩
  | some d => if h : K.val < (f d).size then ⟨if isWhole (f d)[K.val] then 2 else 1, (f d)[K.val]⟩ else ⟨1, .empty⟩

variable {S : Shelf} {n m : Key} {K k X Y q s t : Square}

theorem slab_get {d : Duo} {f : Duo → Array ByteArray} : (slab (some d) f K).get (k.val * 64 + X.val) Y = pick (f d) K k X Y := by
  unfold slab pick
  by_cases h : K.val < (f d).size
  · simp only [h, dite_true]
    cases isWhole (f d)[K.val] <;> simp [Slab.get]
  · simp only [h, dite_false]
    simp [Slab.get, rdSmall, rd1]

theorem slab_kind {d : Duo} {f : Duo → Array ByteArray} : (slab (some d) f K).kind ≠ 0 := by
  unfold slab
  by_cases h : K.val < (f d).size
  · simp only [h, dite_true]; cases isWhole (f d)[K.val] <;> simp
  · simp [h]

/-- White has two men, and Black has a man. -/
def Twin (n : Key) : Prop := n.x ≠ .pawn ∧ n.y ≠ .pawn ∧ n.z ≠ .pawn

instance : Decidable (Twin n) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem Twin.bare (h : Twin n) : n.bare = false := by simp [Key.bare, h.1]
theorem Twin.neat (h : Twin n) : n.neat K X Y = true := by simp [Key.neat, h.1, h.2.1]

namespace Shelf

def sideB (S : Shelf) (n : Key) (K : Square) : Slab := slab S.duos[n]? Duo.b K
def sideW (S : Shelf) (n : Key) (K : Square) : Slab := slab S.duos[n]? Duo.w K

/-- A word for Black to move. -/
@[inline] def wordD (n : Key) (K k X Y : Square) (r : Slab) (i : Nat) : UInt64 := if r.kind = 0 then hiddenQ n K k X Y else r.get i Y

theorem wordD_eq (h : Twin n) : wordD n K k X Y (S.sideB n K) (k.val * 64 + X.val) = S.qb n K k X Y := by
  rw [qb, h.bare, h.neat, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left h.2.1, sideB, wordD]
  cases S.duos[n]? with
  | none => simp [slab, Duo.qb]
  | some d => rw [ite_eq_right slab_kind, slab_get, Duo.qb]

theorem sideW_eq (h : Twin n) : (S.sideW n K).get (k.val * 64 + X.val) Y = S.qw n K k X Y := by
  rw [qw, h.bare, h.neat, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left h.2.1, sideW]
  cases S.duos[n]? with
  | none => simp [slab, Slab.get, Duo.qw]
  | some d => rw [slab_get, Duo.qw]

/-! ## White is to move -/

/-- A move of one of White's men: where to, the squares on the way, and both together. -/
structure Way where
  to : Square
  mid : UInt64
  path : UInt64

def waysAll (x : Kind) (V O : UInt64) : Vector (List Way) 64 := Vector.ofFn fun (X : Square) =>
  ((rides x (V ||| O) X).filter fun e => !mem V e.1).map fun e => ⟨e.1, e.2, e.2 ||| single e.1⟩

/-- Can Black's man stand on all squares of `w` when White's man goes this way? `stop`: the kings and White's other man, `quiet`: White's king and that man.
    `b`: the word after the move -/
@[inline] def Way.fine (e : Way) (k : Square) (w stop quiet : UInt64) (b : Unit → UInt64) : Bool :=
  if e.path &&& stop == 0 then w &&& ~~~(e.mid ||| after (b ()) k e.to) == 0
  else decide (e.to ≠ k) || e.mid &&& quiet != 0 || w &&& ~~~e.mid == 0

/-- The table without the pawn on `t`. (`l`: what has been looked up) -/
def without (S : Shelf) (m : Key) (K t : Square) : List (Square × Slab) → Slab
  | [] => S.sideB (m.hit t) K
  | (p, r) :: l => if p = t then r else without S m K t l

/-- A white pawn goes on. `path`: the squares that have to be empty, `to`: the table after that. (`none`: White gets a third man, and that is too much.) -/
structure Step where
  path : UInt64
  to : Option (Key × Slab)

/-- `stop`: the kings and White's men -/
@[inline] def Step.fine (e : Step) (K k X Y : Square) (w stop : UInt64) : Bool :=
  e.path &&& stop != 0 || w &&& ~~~(e.path ||| match e.to with | none => 0 | some (n, r) => wordD n K k X Y r (k.val * 64 + X.val)) == 0

/-- All moves of the white pawn on `s`. -/
def steps (S : Shelf) (m : Key) (K s : Square) : List Step :=
  (match s.step (0, 1) with
    | none => []
    | some t => if mem (m.V ||| m.O) t then [] else [⟨single t, if t.rank = 7 then none else some (m.pawn s t, S.sideB (m.pawn s t) K)⟩]) ++
  (if s.rank = 1 then match s.step (0, 1), s.step (0, 2) with
    | some u, some t => if mem (m.V ||| m.O) u || mem (m.V ||| m.O) t then [] else [⟨single u ||| single t, some (m.pawn s t, S.sideB (m.pawn s t) K)⟩]
    | _, _ => [] else []) ++
  (([((-1 : Int), (1 : Int)), (1, 1)].filterMap s.step).filter (mem m.O)).map fun t => ⟨0, if t.rank = 7 then none else some (m.pawn s t, S.sideB (m.pawn s t) K)⟩

/-- White is to move, and `w` are the squares of Black's man where he is said to hold. `kings`: where White's king can go, `outs`: what his pawns can do,
    `bad`: where they take Black's man. -/
@[inline] def fineW (S : Shelf) (m : Key) (jumps lines : List Way) (kings : List (Square × Key × Slab)) (pawns : List (Square × Slab)) (here : Slab)
    (outs : List Step) (bad : UInt64) (K k X Y : Square) (w : UInt64) : Bool :=
  let i := k.val * 64 + X.val
  kings.all (fun e => decide (e.1 = X) || decide (e.1 = Y) || w &&& ~~~after (wordD e.2.1 e.1 k X Y e.2.2 i) k e.1 == 0) &&
  jumps.all (fun e => e.fine k w (single K ||| single k ||| single Y) (single K ||| single Y) fun _ =>
    if mem m.O e.to then wordD (m.hit e.to) K k e.to Y (without S m K e.to pawns) (k.val * 64 + e.to.val) else wordD m K k e.to Y here (k.val * 64 + e.to.val)) &&
  lines.all (fun e => e.fine k w (single K ||| single k ||| single X) (single K ||| single X) fun _ =>
    if mem m.O e.to then wordD (m.hit e.to) K k X e.to (without S m K e.to pawns) i else wordD m K k X e.to here i) &&
  (w &&& bad == 0 && outs.all fun e => e.fine K k X Y w (single K ||| single k ||| single X ||| single Y))

/-! ## Black is to move -/

/-- The table without the white pawn on `t`. (`l`: what has been looked up) -/
def gone (S : Shelf) (m : Key) (K t : Square) : List (Square × Slab) → Slab
  | [] => S.sideW (m.lose t) K
  | (p, r) :: l => if p = t then r else gone S m K t l

/-- `b` are the squares of Black's man where he is said to hold, `w` those where he does if White is to move. `kings`: where Black's king can go.
    `aX`, `aY`: White has only the man on `X` or on `Y` left, `fewer`: he has lost a pawn, `stay`: the squares between White's king and a queen on the first rank. -/
@[inline] def fineB (S : Shelf) (m : Key) (stay : List UInt64) (kings : List Square) (here : Slab) (fewer : List (Square × Slab)) (aX aY : Row) (K k X Y : Square) (w b : UInt64) : Bool :=
  let men := m.V ||| m.O ||| single K ||| single k ||| single X ||| single Y
  let r := b &&& ~~~leads m.z men (w &&& ~~~men)
  r == 0 || (
  let r := r &&& ~~~sees m.z men K &&& ~~~gather (fun a => if a &&& men = 0 then ~~~a else 0) stay
  r == 0 || (
  let r := kings.foldl (fun r t => r &&& ~~~less (if t = X then S.qw (m.left m.y) K t Y K else if t = Y then S.qw (m.left m.x) K t X K else (if mem m.V t then S.gone m K t fewer else here).get (t.val * 64 + X.val) Y) t) r
  r == 0 || (
  let r := r &&& ~~~(if mem (aY.get Y) X then sees m.z men X else 0) &&& ~~~(if Y ≠ X ∧ mem (aX.get X) Y = true then sees m.z men Y else 0)
  let r := fewer.foldl (fun r e => r &&& ~~~(if e.1 ≠ X ∧ e.1 ≠ Y ∧ mem (e.2.get (k.val * 64 + X.val) Y) e.1 = true then sees m.z men e.1 else 0)) r
  r == 0 || within r (gather (pushQ S.claims m K k X Y (menOf m K k X Y)) (squares m.O)))))

/-- The squares between White's king on `K` and each queen on the first rank who is on a line with him. -/
def between (m : Key) (K : Square) : List UInt64 := (squares m.stay).flatMap fun v => ((rides .queen 0 v).filter fun e => e.1 = K).map (·.2)

/-- All rows where White's king is on `K`. -/
def swiftBlock (S : Shelf) (m : Key) (jumps lines : Vector (List Way) 64) (K : Square) : Bool :=
  let hereB := S.sideB m K
  let hereW := S.sideW m K
  let hit := mem (hitsB m.O) K
  let kings := nbrs[K].map fun t => (t, m.hit t, S.sideB (m.hit t) t)
  let pawns := (squares m.O).map fun p => (p, S.sideB (m.hit p) K)
  let outs := (squares m.V).flatMap (S.steps m K)
  let bad := hitsW m.V &&& ~~~m.O
  let fewer := (squares m.V).map fun t => (t, S.sideW (m.lose t) K)
  let stay := between m K
  let next := (squares m.stay).map fun v => (v, m.next v, S.sideB (m.next v) K)
  upto (fun k =>
    let calm := !(mem (hitsW m.V) k || mem m.V k)
    let ts := kings.filter fun e => !(mem near[k] e.1 || mem m.V e.1)
    let us := nbrs[k].filter fun t => !(mem m.O t || mem near[K] t || decide (t = K))
    let aX := S.rowsW (m.left m.x) K k
    let aY := S.rowsW (m.left m.y) K k
    upto (fun X =>
      let i := k.val * 64 + X.val
      let jumps := jumps[X]
      upto (fun Y =>
        let w := hereW.get i Y
        let b := wordD m K k X Y hereB i
        (w == 0 || (calm && S.fineW m jumps lines[Y] ts pawns hereB outs bad K k X Y w)) &&
        (b == 0 || ((mem b k == false || next.any fun e => mem (wordD e.2.1 K k X Y e.2.2 i) e.1) && (hit || S.fineB m stay us hereW fewer aX aY K k X Y w (less b k))))) 64) 64) 64

/-! ## It says no more than the slow check -/

theorem without_eq : ∀ {l : List (Square × Slab)}, (∀ e ∈ l, e.2 = S.sideB (m.hit e.1) K) → without S m K t l = S.sideB (m.hit t) K
  | [], _ => rfl
  | (p, r) :: l, h => by
    rw [without]
    split
    · rename_i e; subst e; exact h (p, r) (by simp)
    · exact without_eq fun e he => h e (List.mem_cons_of_mem _ he)

theorem clear_mem {a b : UInt64} (h : (a &&& ~~~b == 0) = true) (ha : mem a q = true) : mem b q = true := within_mem (by rw [within, h]; simp) ha

theorem hit_same (h : mem m.O t = false) : m.hit t = m := by
  have : Scene.less m.O t = m.O := word_ext fun u => by
    rw [mem_less]
    by_cases e : t = u
    · subst e; simp [h]
    · simp [e]
  show { m with O := Scene.less m.O t } = m
  rw [this]

theorem lose_same (h : mem m.V t = false) : m.lose t = m := by
  have : Scene.less m.V t = m.V := word_ext fun u => by
    rw [mem_less]
    by_cases e : t = u
    · subst e; simp [h]
    · simp [e]
  show { m with V := Scene.less m.V t } = m
  rw [this]

theorem gone_eq : ∀ {l : List (Square × Slab)}, (∀ e ∈ l, e.2 = S.sideW (m.lose e.1) K) → S.gone m K t l = S.sideW (m.lose t) K
  | [], _ => rfl
  | (p, r) :: l, h => by
    rw [gone]
    split
    · rename_i e; subst e; exact h (p, r) (by simp)
    · exact gone_eq fun e he => h e (List.mem_cons_of_mem _ he)

theorem menOf_two (h : Twin m) : menOf m K k X Y = m.V ||| m.O ||| single K ||| single k ||| single X ||| single Y := by
  unfold menOf; rw [ite_eq_right h.1, ite_eq_right h.2.1]

/-- What `Way.fine` says about one way. -/
theorem Way.fine_true {e : Way} {o : Square × UInt64} {w stop quiet : UInt64} {b : Unit → UInt64} (he : e = ⟨o.1, o.2, o.2 ||| single o.1⟩)
    (h : e.fine k w stop quiet b = true) (hk : mem stop k = true) (hq : mem w q = true) :
    (o.1 = k → o.2 &&& quiet = 0 → mem o.2 q = true) ∧ ((∀ u, mem stop u = true → o.1 ≠ u ∧ mem o.2 u = false) → mem (o.2 ||| after (b ()) k o.1) q = true) := by
  subst he
  simp only [Way.fine] at h
  split at h
  · rename_i c
    have free : ∀ u, mem stop u = true → o.1 ≠ u ∧ mem o.2 u = false := fun u hu => by
      have : mem ((o.2 ||| single o.1) &&& stop) u = false := by rw [beq_iff_eq.1 c, mem_zero]
      rw [mem_and, hu, Bool.and_true, mem_or, Bool.or_eq_false_iff, mem_single, decide_eq_false_iff_not] at this
      exact ⟨this.2, this.1⟩
    exact ⟨fun e => absurd e (free k hk).1, fun _ => clear_mem h hq⟩
  · rename_i c
    refine ⟨fun e z => ?_, fun free => absurd ?_ c⟩
    · simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at h
      rcases h with (h | h) | h
      · exact absurd e h
      · exact absurd z h
      · exact clear_mem h hq
    · rw [beq_iff_eq]
      refine word_ext fun u => ?_
      rw [mem_and, mem_or, mem_single, mem_zero]
      cases hu : mem stop u with
      | false => simp
      | true => simp [(free u hu).1, (free u hu).2]

theorem mem_stop {a b c u : Square} : mem (single a ||| single b ||| single c) u = true ↔ u = a ∨ u = b ∨ u = c := by
  simp only [mem_or, mem_single, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ((rfl | rfl) | rfl) <;> simp
  · rintro (rfl | rfl | rfl) <;> simp

/-- What `Step.fine` says about one move of a pawn. -/
theorem Step.fine_true {e : Step} {w stop : UInt64} (h : e.fine K k X Y w stop = true) (free : ∀ u, mem e.path u = true → mem stop u = false) (hq : mem w q = true) :
    mem (e.path ||| match e.to with | none => 0 | some (n, r) => wordD n K k X Y r (k.val * 64 + X.val)) q = true := by
  unfold Step.fine at h
  rw [Bool.or_eq_true, bne_iff_ne] at h
  refine clear_mem (h.resolve_left fun ne => ne ?_) hq
  refine word_ext fun u => ?_
  rw [mem_and, mem_zero, Bool.and_eq_false_iff]
  cases hu : mem e.path u with
  | false => exact Or.inl rfl
  | true => exact Or.inr (free u hu)

/-- The moves of one white pawn. -/
theorem steps_row (h : Twin m) {w : UInt64} (hs : mem m.V s = true) (bad : (w &&& (hitsW m.V &&& ~~~m.O) == 0) = true)
    (f : ∀ e ∈ S.steps m K s, e.fine K k X Y w (single K ||| single k ||| single X ||| single Y) = true) (hq : mem w q = true) :
    mem (pawnQ S.claims m K k X Y s) q = true := by
  have twin : ∀ t, Twin (m.pawn s t) := fun t => h
  have none3 : ∀ {t : Square}, newQ S.claims m K k X s t = 0 := by intro t; unfold newQ; rw [ite_eq_left h.2.1]
  have men : ∀ u, mem (menOf m K k X Y) u = (mem (m.V ||| m.O) u || mem (single K ||| single k ||| single X ||| single Y) u) := fun u => by
    rw [menOf_two h]; simp only [mem_or, Bool.or_assoc]
  simp only [pawnQ, mem_and, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, mem_every_of (mem_all q) fun t ht => ?_⟩
  · cases e : s.step (0, 1) with
    | none => exact mem_all q
    | some t =>
      show mem (if mem (menOf m K k X Y) t = true then all else _) q = true
      by_cases c : mem (menOf m K k X Y) t = true
      · rw [ite_eq_left c]; exact mem_all q
      · rw [ite_eq_right c]
        rw [men, Bool.or_eq_true, not_or] at c
        have := Step.fine_true (f ⟨single t, if t.rank = 7 then none else some (m.pawn s t, S.sideB (m.pawn s t) K)⟩ (by
          unfold steps; rw [e]; simp only [List.mem_append]; left; left
          rw [ite_eq_right c.1]; exact List.mem_singleton.2 rfl)) (fun u hu => by
          simp only [mem_single, decide_eq_true_eq] at hu; subst hu; simpa using c.2) hq
        by_cases r : t.rank = 7
        · simp only [r, ite_true, none3] at this ⊢; exact this
        · simp only [r, ite_false] at this ⊢; rw [wordD_eq (twin t)] at this; exact this
  · by_cases r1 : s.rank = 1
    · rw [ite_eq_left r1]
      cases e : s.step (0, 1) with
      | none => exact mem_all q
      | some u =>
        cases e' : s.step (0, 2) with
        | none => exact mem_all q
        | some t =>
          show mem (if (mem (menOf m K k X Y) u || mem (menOf m K k X Y) t) = true then all else _) q = true
          by_cases c : (mem (menOf m K k X Y) u || mem (menOf m K k X Y) t) = true
          · rw [ite_eq_left c]; exact mem_all q
          · rw [ite_eq_right c]
            rw [men, men, Bool.or_eq_true, not_or, Bool.or_eq_true, not_or, Bool.or_eq_true, not_or] at c
            have := Step.fine_true (f ⟨single u ||| single t, some (m.pawn s t, S.sideB (m.pawn s t) K)⟩ (by
              unfold steps; rw [e, e', ite_eq_left r1]; simp only [List.mem_append]; left; right
              rw [ite_eq_right (by rw [Bool.or_eq_true, not_or]; exact ⟨c.1.1, c.2.1⟩)]; exact List.mem_singleton.2 rfl)) (fun v hv => by
              simp only [mem_or, mem_single, Bool.or_eq_true, decide_eq_true_eq] at hv
              rcases hv with rfl | rfl
              · simpa using c.1.2
              · simpa using c.2.2) hq
            simp only at this
            rw [wordD_eq (twin t)] at this; exact this
    · rw [ite_eq_right r1]; exact mem_all q
  · by_cases ho : mem m.O t = true
    · rw [ite_eq_left ho]
      have := Step.fine_true (f ⟨0, if t.rank = 7 then none else some (m.pawn s t, S.sideB (m.pawn s t) K)⟩ (by
        unfold steps; simp only [List.mem_append]; right
        exact List.mem_map.2 ⟨t, List.mem_filter.2 ⟨ht, ho⟩, rfl⟩)) (fun u hu => by simp at hu) hq
      by_cases r : t.rank = 7
      · simp [r] at this
      · simp only [r, ite_false] at this ⊢; rw [wordD_eq (twin t), mem_or, mem_zero, Bool.false_or] at this; exact this
    · rw [ite_eq_right ho]
      split
      · exact mem_all q
      · rw [mem_or, mem_not, mem_single]
        have ne : t ≠ q := by
          rintro rfl
          have : mem (w &&& (hitsW m.V &&& ~~~m.O)) t = true := by
            rw [mem_and, mem_and, mem_not, hq, mem_hitsW.2 ⟨s, hs, ht⟩]; simpa using ho
          rw [beq_iff_eq.1 bad, mem_zero] at this; cases this
        simp [ne]

/-- The rows with White to move. -/
theorem fineW_row (h : Twin m) (calm : mem (hitsW m.V) k = false) (off : mem m.V k = false) {kings : List (Square × Key × Slab)} {pawns : List (Square × Slab)} {outs : List Step}
    (hk : kings = (nbrs[K].map fun t => (t, m.hit t, S.sideB (m.hit t) t)).filter fun e => !(mem near[k] e.1 || mem m.V e.1)) (hp : ∀ e ∈ pawns, e.2 = S.sideB (m.hit e.1) K)
    (ho : ∀ s ∈ squares m.V, ∀ e ∈ S.steps m K s, e ∈ outs)
    (f : S.fineW m (waysAll m.x m.V m.O)[X] (waysAll m.y m.V m.O)[Y] kings pawns (S.sideB m K) outs (hitsW m.V &&& ~~~m.O) K k X Y (S.qw m K k X Y) = true) : rowW S.claims m K k X Y = true := by
  have twin : ∀ t, Twin (m.hit t) := fun t => h
  simp only [fineW, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at f
  obtain ⟨⟨⟨fk, fj⟩, fl⟩, fb, fo⟩ := f
  /- a word after a move of a man to `t` -/
  have word : ∀ (t X Y : Square), (if mem m.O t = true then wordD (m.hit t) K k X Y (S.without m K t pawns) (k.val * 64 + X.val) else wordD m K k X Y (S.sideB m K) (k.val * 64 + X.val)) = S.qb (m.hit t) K k X Y := by
    intro t X Y
    split
    · rw [without_eq hp, wordD_eq (twin t)]
    · rename_i c; rw [wordD_eq h, hit_same (by simpa using c)]
  have go : ∀ q, mem (S.qw m K k X Y) q = true →
      (∀ e ∈ rides m.x (m.V ||| m.O) X, mem m.V e.1 = false → (e.1 = k → e.2 &&& (single K ||| single Y) = 0 → mem e.2 q = true) ∧
        ((∀ u, mem (single K ||| single k ||| single Y) u = true → e.1 ≠ u ∧ mem e.2 u = false) → mem (e.2 ||| after (S.qb (m.hit e.1) K k e.1 Y) k e.1) q = true)) ∧
      (∀ e ∈ rides m.y (m.V ||| m.O) Y, mem m.V e.1 = false → (e.1 = k → e.2 &&& (single K ||| single X) = 0 → mem e.2 q = true) ∧
        ((∀ u, mem (single K ||| single k ||| single X) u = true → e.1 ≠ u ∧ mem e.2 u = false) → mem (e.2 ||| after (S.qb (m.hit e.1) K k X e.1) k e.1) q = true)) := by
    intro q hq
    constructor
    · intro e he nv
      have := fj ⟨e.1, e.2, e.2 ||| single e.1⟩ (by simp only [waysAll, Vector.getElem_ofFn, Fin.getElem_fin, List.mem_map]; exact ⟨e, List.mem_filter.2 ⟨he, by rw [nv]; rfl⟩, rfl⟩)
      have := Way.fine_true (o := e) rfl this (mem_stop.2 (Or.inr (Or.inl rfl))) hq
      rw [word] at this
      exact this
    · intro e he nv
      have := fl ⟨e.1, e.2, e.2 ||| single e.1⟩ (by simp only [waysAll, Vector.getElem_ofFn, Fin.getElem_fin, List.mem_map]; exact ⟨e, List.mem_filter.2 ⟨he, by rw [nv]; rfl⟩, rfl⟩)
      have := Way.fine_true (o := e) rfl this (mem_stop.2 (Or.inr (Or.inl rfl))) hq
      rw [word] at this
      exact this
  unfold rowW
  show (S.qw m K k X Y == 0 || _) = true
  rw [Bool.or_eq_true]
  right
  rw [Bool.and_eq_true]
  constructor
  · refine within_of fun q hq => ?_
    obtain ⟨gx, gy⟩ := go q hq
    unfold quietQ
    rw [ite_eq_right (by rw [calm]; decide), ite_eq_right h.1, ite_eq_right h.2.1, ite_eq_right h.1, ite_eq_right h.2.1, mem_and, Bool.and_eq_true]
    constructor
    · unfold cover
      refine mem_every_of (mem_all q) fun e he => ?_
      split
      · rename_i c; rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at c; exact (gx e he (by rw [c.1]; exact off)).1 c.1 c.2
      · exact mem_all q
    · unfold cover
      refine mem_every_of (mem_all q) fun e he => ?_
      split
      · rename_i c; rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at c; exact (gy e he (by rw [c.1]; exact off)).1 c.1 c.2
      · exact mem_all q
  · refine within_of fun q hq => ?_
    obtain ⟨gx, gy⟩ := go q hq
    unfold whiteQ
    simp only
    refine mem_every_of ?_ fun s hs => steps_row h (mem_squares.1 hs) fb (fun e he => fo e (ho s hs e he)) hq
    rw [ite_eq_right h.1, ite_eq_right h.2.1]
    refine mem_every_of (mem_every_of (mem_every_of (mem_all q) fun t ht => ?_) fun e he => ?_) fun e he => ?_
    · split
      · exact mem_all q
      · rename_i c
        rw [ite_eq_right h.1, ite_eq_right h.2.1]
        simp only [h.1, h.2.1, ne_eq, not_false_eq_true, decide_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, not_or] at c
        have := fk (t, m.hit t, S.sideB (m.hit t) t) (by rw [hk]; exact List.mem_filter.2 ⟨List.mem_map.2 ⟨t, ht, rfl⟩, by simpa using c.1.1⟩)
        simp only [c.1.2, c.2, false_or] at this
        have := clear_mem this hq
        rw [wordD_eq (twin t)] at this
        exact this
    · split
      · exact mem_all q
      · rename_i c
        simp only [h.2.1, ne_eq, not_false_eq_true, decide_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, not_or] at c
        have := (gx e he (by simpa using c.1.1.1.2)).2 fun u hu => by
          rcases mem_stop.1 hu with rfl | rfl | rfl
          · exact ⟨c.1.1.1.1.1, by simpa using c.1.1.2⟩
          · exact ⟨c.1.1.1.1.2, by simpa using c.1.2⟩
          · exact ⟨c.2.1, by simpa using c.2.2⟩
        exact this
    · split
      · exact mem_all q
      · rename_i c
        simp only [h.1, ne_eq, not_false_eq_true, decide_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, not_or] at c
        have := (gy e he (by simpa using c.1.1.1.2)).2 fun u hu => by
          rcases mem_stop.1 hu with rfl | rfl | rfl
          · exact ⟨c.1.1.1.1.1, by simpa using c.1.1.2⟩
          · exact ⟨c.1.1.1.1.2, by simpa using c.1.2⟩
          · exact ⟨c.2.1, by simpa using c.2.2⟩
        exact this

theorem mem_foldl_out {α : Type} {f : α → UInt64} : ∀ {l : List α} {r : UInt64}, mem r q = true → (∀ t ∈ l, mem (f t) q = false) → mem (l.foldl (fun r t => r &&& ~~~f t) r) q = true
  | [], _, h, _ => h
  | t :: l, r, h, no => mem_foldl_out (l := l) (by rw [mem_and, mem_not, h, no t (by simp)]; rfl) fun u hu => no u (List.mem_cons_of_mem _ hu)

theorem zero_mem {r : UInt64} (h : (r == 0) = true) (hq : mem r q = true) : False := by rw [beq_iff_eq.1 h, mem_zero] at hq; cases hq

theorem out1 {r a : UInt64} (h : mem r q = true) (ha : mem a q = false) : mem (r &&& ~~~a) q = true := by rw [mem_and, mem_not, h, ha]; rfl
theorem out2 {r a b : UInt64} (h : mem r q = true) (ha : mem a q = false) (hb : mem b q = false) : mem (r &&& ~~~a &&& ~~~b) q = true := out1 (out1 h ha) hb

theorem lost_first {α : Type} {f : Key → Square → Square → α} (h : m.x ≠ .pawn) : lost m K X Y X f = f (m.left m.y) Y K := by
  unfold lost; rw [ite_eq_left ⟨h, rfl⟩]
theorem lost_second {α : Type} {f : Key → Square → Square → α} (h : m.y ≠ .pawn) (ne : Y ≠ X) : lost m K X Y Y f = f (m.left m.x) X K := by
  unfold lost; rw [ite_eq_right (fun a => ne a.2), ite_eq_left ⟨h, rfl⟩]

theorem lost_pawn {α : Type} {f : Key → Square → Square → α} (ne : t ≠ X) (ne' : t ≠ Y) : lost m K X Y t f = f (m.lose t) X Y := by
  unfold lost; rw [ite_eq_right (fun a => ne a.2), ite_eq_right (fun a => ne' a.2)]

/-- The rows with Black to move. -/
theorem fineB_row (h : Twin m) (no : mem (hitsB m.O) K = false) {fewer : List (Square × Slab)} (hf : fewer = (squares m.V).map fun t => (t, S.sideW (m.lose t) K)) {us : List Square} (hu : us = nbrs[k].filter fun t => !(mem m.O t || mem near[K] t || decide (t = K)))
    {b : UInt64} (hq : mem b q = true) (f : S.fineB m (between m K) us (S.sideW m K) fewer (S.rowsW (m.left m.x) K k) (S.rowsW (m.left m.y) K k) K k X Y (S.qw m K k X Y) b = true) :
    mem (blackQ S.claims m K k X Y) q = true := by
  have bigX : Big (m.left m.x) := ⟨h.1, rfl⟩
  have bigY : Big (m.left m.y) := ⟨h.2.1, rfl⟩
  have hm : menOf m K k X Y = m.V ||| m.O ||| single K ||| single k ||| single X ||| single Y := menOf_two h
  have hg : ∀ t, S.gone m K t fewer = S.sideW (m.lose t) K := fun t => gone_eq fun e he => by
    rw [hf] at he; obtain ⟨p, _, rfl⟩ := List.mem_map.1 he; rfl
  have twin : ∀ t, Twin (m.lose t) := fun t => h
  have less_eq : ∀ (t : Square) (i : Nat), (if mem m.V t = true then S.gone m K t fewer else S.sideW m K).get i Y = (S.sideW (m.lose t) K).get i Y := by
    intro t i
    split
    · rw [hg]
    · rename_i c; rw [lose_same (by simpa using c)]
  unfold blackQ
  rw [ite_eq_right (by rw [no]; decide)]
  simp only [mem_or, Bool.or_eq_true]
  simp only [fineB, ← hm, rowsW_eq bigX, rowsW_eq bigY] at f
  /- his man goes somewhere -/
  cases c1 : mem (leads m.z (menOf m K k X Y) (S.qw m K k X Y &&& ~~~menOf m K k X Y)) q with
  | true => exact Or.inl (Or.inl (Or.inl (Or.inr c1)))
  | false =>
  have q1 := out1 hq c1
  rw [Bool.or_eq_true] at f
  rcases f with f | f
  · exact (zero_mem f q1).elim
  cases c2 : mem (sees m.z (menOf m K k X Y) K) q with
  | true => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl))))
  | false =>
  cases c0 : mem (gather (fun a => if a &&& menOf m K k X Y = 0 then ~~~a else 0) (between m K)) q with
  | true =>
    right
    obtain ⟨a, ha, c0⟩ := mem_gather.1 c0
    obtain ⟨v, hv, ha⟩ := List.mem_flatMap.1 ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
    obtain ⟨he, eK⟩ := List.mem_filter.1 he
    unfold stays
    rw [ite_eq_right fun no => by rw [no] at hv; simp [mem_squares] at hv]
    refine mem_gather.2 ⟨v, hv, ?_⟩
    rw [mem_or, Bool.or_eq_true]
    left
    refine mem_gather.2 ⟨e, he, ?_⟩
    split at c0
    · rename_i free
      rw [ite_eq_left ⟨of_decide_eq_true eK, free⟩]; exact c0
    · simp at c0
  | false =>
  have q2 := out2 q1 c2 c0
  rw [Bool.or_eq_true] at f
  rcases f with f | f
  · exact (zero_mem f q2).elim
  /- his king goes somewhere -/
  by_cases c3 : ∃ t ∈ us, mem (less (if t = X then S.qw (m.left m.y) K t Y K else if t = Y then S.qw (m.left m.x) K t X K else (if mem m.V t = true then S.gone m K t fewer else S.sideW m K).get (t.val * 64 + X.val) Y) t) q = true
  · obtain ⟨t, ht, w⟩ := c3
    refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_gather.2 ?_)))))
    rw [hu] at ht
    obtain ⟨ht, c⟩ := List.mem_filter.1 ht
    refine ⟨t, ht, ?_⟩
    unfold kingQ
    rw [ite_eq_right (by simpa using c)]
    unfold lost
    split at w
    · rename_i e; rw [ite_eq_left ⟨h.1, e⟩]; exact w
    · rename_i e
      rw [ite_eq_right fun a => e a.2]
      split at w
      · rename_i e'; rw [ite_eq_left ⟨h.2.1, e'⟩]; exact w
      · rename_i e'; rw [ite_eq_right fun a => e' a.2]; rw [less_eq, sideW_eq (twin t)] at w; exact w
  have q3 := mem_foldl_out q2 fun t ht => by
    cases e : mem (less (if t = X then S.qw (m.left m.y) K t Y K else if t = Y then S.qw (m.left m.x) K t X K else (if mem m.V t = true then S.gone m K t fewer else S.sideW m K).get (t.val * 64 + X.val) Y) t) q with
    | false => rfl
    | true => exact absurd ⟨t, ht, e⟩ c3
  rw [Bool.or_eq_true] at f
  rcases f with f | f
  · exact (zero_mem f q3).elim
  /- his man takes one of White's -/
  have inX : X ∈ squares (whites m X Y) := mem_squares.2 (by unfold whites; rw [ite_eq_right h.1]; simp)
  have inY : Y ∈ squares (whites m X Y) := mem_squares.2 (by unfold whites; rw [ite_eq_right h.2.1]; simp)
  cases c4 : mem (if mem (S.qw (m.left m.y) K k Y K) X = true then sees m.z (menOf m K k X Y) X else 0) q with
  | true =>
    refine Or.inl (Or.inl (Or.inr (mem_gather.2 ⟨X, inX, ?_⟩)))
    unfold takeQ
    rw [lost_first h.1]; exact c4
  | false =>
  cases c5 : mem (if Y ≠ X ∧ mem (S.qw (m.left m.x) K k X K) Y = true then sees m.z (menOf m K k X Y) Y else 0) q with
  | true =>
    split at c5
    · rename_i c
      refine Or.inl (Or.inl (Or.inr (mem_gather.2 ⟨Y, inY, ?_⟩)))
      unfold takeQ
      rw [lost_second h.2.1 c.1]
      show mem (if mem (S.qw (m.left m.x) K k X K) Y = true then _ else _) q = true
      rw [ite_eq_left c.2]; exact c5
    · rw [mem_zero] at c5; cases c5
  | false =>
  have q4 := out2 q3 c4 c5
  /- his man takes a pawn -/
  by_cases c6 : ∃ e ∈ fewer, mem (if e.1 ≠ X ∧ e.1 ≠ Y ∧ mem (e.2.get (k.val * 64 + X.val) Y) e.1 = true then sees m.z (menOf m K k X Y) e.1 else 0) q = true
  · obtain ⟨e, he, w⟩ := c6
    rw [hf] at he; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
    simp only at w
    split at w
    · rename_i c
      refine Or.inl (Or.inl (Or.inr (mem_gather.2 ⟨t, mem_squares.2 (by unfold whites; rw [mem_or, mem_or, mem_squares.1 ht]; simp), ?_⟩)))
      unfold takeQ
      rw [lost_pawn c.1 c.2.1]
      have l := c.2.2
      rw [sideW_eq (twin t)] at l
      show mem (if mem (S.qw (m.lose t) K k X Y) t = true then _ else _) q = true
      rw [ite_eq_left l]; exact w
    · rw [mem_zero] at w; cases w
  have q4 := mem_foldl_out (l := fewer) (f := fun (e : Square × Slab) => if e.1 ≠ X ∧ e.1 ≠ Y ∧ mem (e.2.get (k.val * 64 + X.val) Y) e.1 = true then sees m.z (menOf m K k X Y) e.1 else 0) q4 fun e he => by
    cases w : mem (if e.1 ≠ X ∧ e.1 ≠ Y ∧ mem (e.2.get (k.val * 64 + X.val) Y) e.1 = true then sees m.z (menOf m K k X Y) e.1 else 0) q with
    | false => rfl
    | true => exact absurd ⟨e, he, w⟩ c6
  rw [Bool.or_eq_true] at f
  rcases f with f | f
  · exact (zero_mem f q4).elim
  · exact Or.inl (Or.inr (within_mem f q4))

/-- All rows of such a table are fine. -/
theorem swiftBlock_fine (h : Twin m) (f : S.swiftBlock m (waysAll m.x m.V m.O) (waysAll m.y m.V m.O) K = true) : S.fineBlock m K = true := by
  unfold fineBlock
  refine List.all_eq_true.2 fun k _ => List.all_eq_true.2 fun X _ => List.all_eq_true.2 fun Y _ => ?_
  have f := upto_true (upto_true (upto_true f k k.isLt) X X.isLt) Y Y.isLt
  simp only [sideW_eq h, wordD_eq h, Bool.and_eq_true] at f
  obtain ⟨w, b⟩ := f
  rw [Bool.and_eq_true]
  constructor
  · rw [Bool.or_eq_true] at w
    rcases w with w | w
    · unfold rowW; show (S.qw m K k X Y == 0 || _) = true; rw [w, Bool.true_or]
    · rw [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at w
      exact fineW_row h w.1.1 w.1.2 rfl (fun e he => by obtain ⟨p, _, rfl⟩ := List.mem_map.1 he; rfl) (fun s hs e he => List.mem_flatMap.2 ⟨s, hs, he⟩) w.2
  · unfold rowB
    show (S.qb m K k X Y == 0 || _) = true
    rw [Bool.or_eq_true] at b ⊢
    refine b.imp id fun b => ?_
    rw [Bool.and_eq_true] at b ⊢
    constructor
    rotate_left
    · have b := b.1
      rw [Bool.or_eq_true] at b ⊢
      rcases b with b | b
      · rw [Bool.or_eq_true]; exact Or.inl (Or.inl b)
      · right
        obtain ⟨e, he, b⟩ := List.any_eq_true.1 b
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 he
        dsimp only at b
        rw [wordD_eq (show Twin (m.next v) from ⟨h.1, h.2.1, by simp [Key.next]⟩)] at b
        exact List.any_eq_true.2 ⟨v, hv, b⟩
    refine within_of fun q hq => ?_
    cases no : mem (hitsB m.O) K with
    | true => unfold blackQ; simp only [no, ite_true, mem_all]
    | false => exact fineB_row h no rfl rfl (b := less (S.qb m K k X Y) k) hq (by simpa [no] using b.2)

/-- All rows of a table where White has two men, the quick way if there is one. -/
def swiftDuo (S : Shelf) (m : Key) : Bool :=
  if Twin m then
    (Square.all.map fun K => Task.spawn fun _ =>
      let m := m.fresh
      S.fresh.swiftBlock m (waysAll m.x m.V m.O) (waysAll m.y m.V m.O) K).all (·.get)
  else S.fineDuo m

theorem swiftDuo_fine (h : S.swiftDuo m = true) : S.fineDuo m = true := by
  unfold swiftDuo at h
  split at h
  · rename_i twin
    simp only [List.all_map, List.all_eq_true, Function.comp_apply] at h
    unfold fineDuo
    simp only [List.all_map, List.all_eq_true, Function.comp_apply]
    intro K hK
    exact swiftBlock_fine twin (h K hK)
  · exact h

end Shelf

end Solve
