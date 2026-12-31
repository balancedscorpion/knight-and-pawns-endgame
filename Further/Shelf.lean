import Further.Grow

/-!
# Tables that are really there

A `Shelf` holds tables: for each `Key` the squares of Black's king that Black needs, and for those the words of `Claims`.
Where there is no table the claim is empty. (Only where White's king would be in check from Black's man or a pawn, with Black to move,
everything is claimed: White can't have gone there.)

`Shelf.fineTab`, `Shelf.fineDuo` and `Shelf.fineWait` look at every row of one table and check what `Claims.Keeps` asks for (`Shelf.at_of`).
Where the tables come from doesn't matter for that. (`Further/Make.lean` makes them.)
-/

namespace Solve

open Scene

/-- The `i`th word, eight bytes each. Where there is none: 0. -/
def rd8 (a : ByteArray) (i : Nat) : UInt64 :=
  let j := 8 * i
  if h : j + 7 < a.size then
    (a[j]).toUInt64 ||| (a[j+1]).toUInt64 <<< 8 ||| (a[j+2]).toUInt64 <<< 16 ||| (a[j+3]).toUInt64 <<< 24 |||
    (a[j+4]).toUInt64 <<< 32 ||| (a[j+5]).toUInt64 <<< 40 ||| (a[j+6]).toUInt64 <<< 48 ||| (a[j+7]).toUInt64 <<< 56
  else 0

theorem toNat_small {n : Nat} (h : n < 4294967296) : (USize.ofNat n).toNat = n := by
  rcases System.Platform.numBits_eq with b | b <;> simp only [USize.toNat_ofNat', b] <;> omega

theorem uget_eq {a : ByteArray} {u : USize} {n : Nat} (e : u.toNat = n) (h : u.toNat < a.size) (h' : n < a.size) : a.uget u h = a[n] := by
  subst e; rfl

/-- The same, but so that the computer can read the eight bytes in one go. -/
@[inline] def rd8Quick (a : ByteArray) (i : Nat) : UInt64 :=
  if h : 8 * i + 7 < a.size ∧ 8 * i + 7 < 4294967295 then
    let j : USize := USize.ofNat (8 * i)
    have e : ∀ {n : Nat}, n < 8 → (j + USize.ofNat n).toNat = 8 * i + n := fun {n} hn => by
      have : j.toNat = 8 * i := toNat_small (by omega)
      rw [USize.toNat_add, this, toNat_small (by omega)]
      rcases System.Platform.numBits_eq with b | b <;> rw [b] <;> omega
    have e0 : j.toNat = 8 * i := toNat_small (by omega)
    (a.uget j (by omega)).toUInt64 ||| (a.uget (j + 1) (by have := e (n := 1) (by omega); rw [show (1 : USize) = USize.ofNat 1 from rfl]; omega)).toUInt64 <<< 8 |||
    (a.uget (j + 2) (by have := e (n := 2) (by omega); rw [show (2 : USize) = USize.ofNat 2 from rfl]; omega)).toUInt64 <<< 16 |||
    (a.uget (j + 3) (by have := e (n := 3) (by omega); rw [show (3 : USize) = USize.ofNat 3 from rfl]; omega)).toUInt64 <<< 24 |||
    (a.uget (j + 4) (by have := e (n := 4) (by omega); rw [show (4 : USize) = USize.ofNat 4 from rfl]; omega)).toUInt64 <<< 32 |||
    (a.uget (j + 5) (by have := e (n := 5) (by omega); rw [show (5 : USize) = USize.ofNat 5 from rfl]; omega)).toUInt64 <<< 40 |||
    (a.uget (j + 6) (by have := e (n := 6) (by omega); rw [show (6 : USize) = USize.ofNat 6 from rfl]; omega)).toUInt64 <<< 48 |||
    (a.uget (j + 7) (by have := e (n := 7) (by omega); rw [show (7 : USize) = USize.ofNat 7 from rfl]; omega)).toUInt64 <<< 56
  else rd8 a i

@[csimp] theorem rd8_quick : @rd8 = @rd8Quick := by
  funext a i
  unfold rd8Quick
  split
  · rename_i h
    have e : ∀ {n : Nat}, n < 8 → (USize.ofNat (8 * i) + USize.ofNat n).toNat = 8 * i + n := fun {n} hn => by
      have : (USize.ofNat (8 * i)).toNat = 8 * i := toNat_small (by omega)
      rw [USize.toNat_add, this, toNat_small (by omega)]
      rcases System.Platform.numBits_eq with b | b <;> rw [b] <;> omega
    have r : ∀ (n : Nat) (u : USize) (w : u = USize.ofNat (8 * i) + USize.ofNat n) (hn : n < 8) (q : u.toNat < a.size), a.uget u q = a[8 * i + n]'(by omega) := fun n u w hn q =>
      uget_eq (by rw [w]; exact e hn) q _
    have r0 : ∀ (q : (USize.ofNat (8 * i)).toNat < a.size), a.uget (USize.ofNat (8 * i)) q = a[8 * i]'(by omega) := fun q => uget_eq (toNat_small (by omega)) q _
    rw [rd8, dite_eq_left h.1]
    simp only [r0, r 1 (USize.ofNat (8 * i) + 1) rfl (by omega), r 2 (USize.ofNat (8 * i) + 2) rfl (by omega), r 3 (USize.ofNat (8 * i) + 3) rfl (by omega), r 4 (USize.ofNat (8 * i) + 4) rfl (by omega), r 5 (USize.ofNat (8 * i) + 5) rfl (by omega), r 6 (USize.ofNat (8 * i) + 6) rfl (by omega), r 7 (USize.ofNat (8 * i) + 7) rfl (by omega)]
  · rfl

/-- A table. `at_` has the number of the block for each square of Black's king (255: there is none), `b` the words for Black to move, `w` for White to move.
    A block has a word for each square of White's king, or, if Black has a man and White has one, too, for each square of White's king and each of White's man. -/
structure Tab where
  at_ : ByteArray
  b : ByteArray
  w : ByteArray
  deriving Inhabited

@[inline] def Tab.block (t : Tab) (k : Square) : Nat := (t.at_.get! k.val).toNat
/-- The number of the word. -/
@[inline] def Tab.small (t : Tab) (K k : Square) : Nat := t.block k * 64 + K.val
@[inline] def Tab.big (t : Tab) (K k X : Square) : Nat := (t.block k * 64 + K.val) * 64 + X.val

/-- White has two men, and Black has one: a block for each square of White's king. Its size says what is in it:
    * 2,097,152 bytes, the whole block: a word for each square of Black's king and of White's men `X` and `Y`;
    * 262,144 bytes: only the words for `Y` on the last rank. That's where White's second man has just been made;
    * any other size: a byte for each square of Black's king, of `X` and of `Y`, with the squares of Black's man on the first rank. That's where he has just been made. -/
structure Duo where
  b : Array ByteArray
  w : Array ByteArray
  deriving Inhabited

/-- White has two men, and Black has only pawns: a word for the two kings and White's second man, with the squares of his first one where Black holds. -/
structure Wait where
  b : ByteArray
  w : ByteArray
  deriving Inhabited

@[inline] def code (K k Y : Square) : Nat := (K.val * 64 + k.val) * 64 + Y.val

/-- One byte. Where there is none: 0. -/
@[inline] def rd1 (a : ByteArray) (i : Nat) : UInt64 := if h : i < a.size then a[i].toUInt64 else 0

/-- Is it a whole block? -/
@[inline] def isWhole (a : ByteArray) : Bool := a.size == 2097152

/-- What a smaller block says. (`i` stands for Black's king and White's first man.) -/
@[inline] def rdSmall (a : ByteArray) (i : Nat) (Y : Square) : UInt64 :=
  if a.size = 262144 then (if Y.val < 56 then 0 else rd8 a (i * 8 + (Y.val - 56))) else rd1 a (i * 64 + Y.val)

/-- One word of the blocks `a`. -/
def pick (a : Array ByteArray) (K k X Y : Square) : UInt64 :=
  if h : K.val < a.size then
    if isWhole a[K.val] then rd8 a[K.val] ((k.val * 64 + X.val) * 64 + Y.val) else rdSmall a[K.val] (k.val * 64 + X.val) Y
  else 0

@[inline] def square (n : Nat) : Square := ⟨n % 64, Nat.mod_lt _ (by decide)⟩

instance : Hashable Kind := ⟨fun x => match x with | .pawn => 0 | .knight => 1 | .bishop => 2 | .rook => 3 | .queen => 4 | .king => 5⟩
instance : Hashable Key := ⟨fun m => mixHash m.V (mixHash m.O (hash m.x + 8 * hash m.y + 64 * hash m.z))⟩

structure Shelf where
  tabs : Std.HashMap Key Tab
  duos : Std.HashMap Key Duo
  waits : Std.HashMap Key Wait
  deriving Inhabited

/-! Threads that use the same key or the same shelf in their inner loops wait for each other, because they count together how often it is in use. So each thread gets its own copy. -/

@[noinline] def Key.make (x y z : Kind) (V O : UInt64) : Key := ⟨x, y, z, V, O⟩
def Key.fresh (m : Key) : Key := Key.make m.x m.y m.z m.V m.O
theorem Key.fresh_eq (m : Key) : m.fresh = m := rfl
@[noinline] def Shelf.make (tabs : Std.HashMap Key Tab) (duos : Std.HashMap Key Duo) (waits : Std.HashMap Key Wait) : Shelf := ⟨tabs, duos, waits⟩
def Shelf.fresh (S : Shelf) : Shelf := Shelf.make S.tabs S.duos S.waits
theorem Shelf.fresh_eq (S : Shelf) : S.fresh = S := rfl

/-- Black is to move, he has only pawns. If one of them attacks White's king, White can't have gone there. -/
@[inline] def hiddenA (m : Key) (K : Square) : UInt64 := if mem (hitsB m.O) K then all else 0
/-- Black is to move, and he has a man, too. The squares from which that one attacks White's king. -/
@[inline] def hiddenQ (m : Key) (K k X Y : Square) : UInt64 := less (if mem (hitsB m.O) K then all else sees m.z (menOf m K k X Y) K) k

/-- Do `X` and `Y` say where White's men stand? If there is none, they have to be the square of his king. -/
@[inline] def Key.neat (m : Key) (K X Y : Square) : Bool := (decide (m.x ≠ .pawn) || decide (X = K)) && (decide (m.y ≠ .pawn) || decide (Y = K))

@[inline] def Tab.ab (t : Option Tab) (m : Key) (K k : Square) : UInt64 := match t with
  | none => hiddenA m K
  | some t => if t.block k = 255 then hiddenA m K else rd8 t.b (t.small K k)
@[inline] def Tab.aw (t : Option Tab) (K k : Square) : UInt64 := match t with
  | none => 0
  | some t => if t.block k = 255 then 0 else rd8 t.w (t.small K k)
@[inline] def Tab.qb (t : Option Tab) (m : Key) (K k X Y : Square) : UInt64 := match t with
  | none => hiddenQ m K k X Y
  | some t => if t.block k = 255 then hiddenQ m K k X Y else rd8 t.b (if m.x = .pawn then t.small K k else t.big K k X)
@[inline] def Tab.qw (t : Option Tab) (m : Key) (K k X : Square) : UInt64 := match t with
  | none => 0
  | some t => if t.block k = 255 then 0 else rd8 t.w (if m.x = .pawn then t.small K k else t.big K k X)
@[inline] def Duo.qb (t : Option Duo) (m : Key) (K k X Y : Square) : UInt64 := match t with
  | none => hiddenQ m K k X Y
  | some t => pick t.b K k X Y
@[inline] def Duo.qw (t : Option Duo) (K k X Y : Square) : UInt64 := match t with
  | none => 0
  | some t => pick t.w K k X Y

namespace Shelf

def ab (S : Shelf) (m : Key) (K k : Square) : UInt64 := if m.bare then all else if m.z ≠ .pawn ∨ m.y ≠ .pawn then 0 else Tab.ab S.tabs[m]? m K k
def aw (S : Shelf) (m : Key) (K k : Square) : UInt64 := if m.bare then all else if m.z ≠ .pawn ∨ m.y ≠ .pawn then 0 else Tab.aw S.tabs[m]? K k
def qb (S : Shelf) (m : Key) (K k X Y : Square) : UInt64 :=
  if m.bare then all else if m.neat K X Y = false then 0 else if m.y ≠ .pawn then Duo.qb S.duos[m]? m K k X Y else Tab.qb S.tabs[m]? m K k X Y
def qw (S : Shelf) (m : Key) (K k X Y : Square) : UInt64 :=
  if m.bare then all else if m.neat K X Y = false then 0 else if m.y ≠ .pawn then Duo.qw S.duos[m]? K k X Y else Tab.qw S.tabs[m]? m K k X
/-- Black's man is new, on `t`. For which squares of White's man does he hold? -/
def new (S : Shelf) (m : Key) (t K k : Square) : UInt64 :=
  if m.bare then all else if m.y ≠ .pawn then 0 else if m.x = .pawn then (if mem (S.qw m K k K K) t then single K else 0) else
    let T := S.tabs[m]?
    gather (fun X => if mem (Tab.qw T m K k X) t then single X else 0) Square.all

def tb (S : Shelf) (m : Key) (K k Y : Square) : UInt64 := match S.waits[m]? with
  | none => 0
  | some d => rd8 d.b (code K k Y)
def tw (S : Shelf) (m : Key) (K k Y : Square) : UInt64 := match S.waits[m]? with
  | none => 0
  | some d => rd8 d.w (code K k Y)

def claims (S : Shelf) : Claims := ⟨S.ab, S.aw, S.qb, S.qw, S.new, S.tb, S.tw⟩

/-! ## The check -/

/-- Is there nothing in `a` that isn't in `b`? -/
@[inline] def within (a b : UInt64) : Bool := a == 0 || a &&& ~~~b == 0

/-- A row where Black has only pawns. -/
def rowA (C : Claims) (m : Key) (K k : Square) : Bool :=
  within (C.aw m K k) (quietA m K k) && (C.aw m K k == 0 || within (C.aw m K k) (whiteA C m K k)) &&
  (let rest := C.ab m K k; rest == 0 || (let rest := rest &&& ~~~blackA C m K k; rest == 0 || (squares rest).all fun X => stuck m K k X))

/-- Rows where he has a queen or a knight; White is to move. -/
def rowW (C : Claims) (m : Key) (K k X Y : Square) : Bool :=
  let w := C.qw m K k X Y; w == 0 || (within w (quietQ m K k X Y) && within w (whiteQ C m K k X Y))
/-- The same, Black is to move. -/
def rowB (C : Claims) (m : Key) (K k X Y : Square) : Bool :=
  let b := C.qb m K k X Y; b == 0 || (within (less b k) (blackQ C m K k X Y) && (mem b k == false || (decide (m.y = .pawn) && (like m.x).all fun x => mem (C.ab (m.alone x) K k) X) || heir C m K k X Y))

/-- All rows of a table. -/
def fineTab (S : Shelf) (m : Key) (t : Tab) : Bool :=
  Square.all.all fun k => t.block k = 255 || Square.all.all fun K =>
    if m.z = .pawn then rowA S.claims m K k
    else if m.x = .pawn then rowW S.claims m K k K K && rowB S.claims m K k K K
    else Square.all.all fun X => rowW S.claims m K k X K && rowB S.claims m K k X K
/-- All rows of a table where White has two men and his king is on `K`. -/
def fineBlock (S : Shelf) (m : Key) (K : Square) : Bool :=
  Square.all.all fun k => Square.all.all fun X => Square.all.all fun Y => rowW S.claims m K k X Y && rowB S.claims m K k X Y
/-- All rows of it, for each square of his king at the same time. -/
def fineDuo (S : Shelf) (m : Key) : Bool := (Square.all.map fun K => Task.spawn fun _ => S.fineBlock m K).all (·.get)

/-- All places where White has two men and Black has only pawns. -/
def fineWait (S : Shelf) (m : Key) : Bool := Square.all.all fun K => Square.all.all fun k => Square.all.all fun Y =>
  ((squares (S.tw m K k Y)).all fun X => mem (quietQ m K k X Y) k && whiteT S.claims m K k X Y) &&
  ((squares (S.tb m K k Y)).all fun X => mem (answerA S.claims ⟨.pawn, .pawn, .pawn, m.V, m.O⟩ K k Y m.x m.y) X || blackT S.claims m K k X Y)

/-! ## That is enough -/

theorem within_mem {a b : UInt64} (h : within a b = true) {s : Square} (hs : mem a s = true) : mem b s = true := by
  simp only [within, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · simp at hs
  · have := congrArg (mem · s) h
    simp only [mem_and, mem_not, mem_zero, hs, Bool.true_and, Bool.not_eq_false'] at this
    exact this

theorem ne_zero_of_mem {w : UInt64} {s : Square} (h : mem w s = true) : (w == 0) = false := by
  cases e : w == 0 with
  | false => rfl
  | true => rw [beq_iff_eq] at e; subst e; simp at h

variable {S : Shelf} {m : Key} {K k X Y q : Square}

theorem rowW_true {C : Claims} (h : rowW C m K k X Y = true) (hq : mem (C.qw m K k X Y) q = true) : mem (quietQ m K k X Y) q = true ∧ mem (whiteQ C m K k X Y) q = true := by
  simp only [rowW, ne_zero_of_mem hq, Bool.false_or, Bool.and_eq_true] at h
  exact ⟨within_mem h.1 hq, within_mem h.2 hq⟩

theorem rowB_true {C : Claims} (h : rowB C m K k X Y = true) (hq : mem (C.qb m K k X Y) q = true) :
    (q ≠ k → mem (blackQ C m K k X Y) q = true) ∧ (q = k → (m.y = .pawn ∧ ∀ x ∈ like m.x, mem (C.ab (m.alone x) K k) X = true) ∨ heir C m K k X Y = true) := by
  simp only [rowB, ne_zero_of_mem hq, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, or_assoc] at h
  refine ⟨fun ne => within_mem h.1 ?_, fun e => ?_⟩
  · rw [mem_less, hq]; simpa using Ne.symm ne
  · subst e; exact h.2.resolve_left (by simp [hq])

/-- The table for `m`, if there is one, passes. -/
def TabFine (S : Shelf) (m : Key) : Prop := ∀ t, S.tabs[m]? = some t → S.fineTab m t = true
def DuoFine (S : Shelf) (m : Key) : Prop := ∀ d, S.duos[m]? = some d → S.fineDuo m = true
def WaitFine (S : Shelf) (m : Key) : Prop := ∀ d, S.waits[m]? = some d → S.fineWait m = true

theorem duo_rows (h : S.DuoFine m) {d : Duo} (hd : S.duos[m]? = some d) (K k X Y : Square) : rowW S.claims m K k X Y = true ∧ rowB S.claims m K k X Y = true := by
  have e := h d hd
  simp only [fineDuo, List.all_map, List.all_eq_true, Function.comp_apply] at e
  have e : S.fineBlock m K = true := e K (Square.mem_all K)
  simp only [fineBlock, List.all_eq_true, Bool.and_eq_true] at e
  exact e k (Square.mem_all k) X (Square.mem_all X) Y (Square.mem_all Y)

theorem tab_rows (h : S.TabFine m) {t : Tab} (ht : S.tabs[m]? = some t) (hk : t.block k ≠ 255) (K : Square) :
    (if m.z = .pawn then rowA S.claims m K k
    else if m.x = .pawn then rowW S.claims m K k K K && rowB S.claims m K k K K
    else Square.all.all fun X => rowW S.claims m K k X K && rowB S.claims m K k X K) = true := by
  have := h t ht
  simp only [fineTab, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
  exact (this k (Square.mem_all k)).resolve_left hk K (Square.mem_all K)

theorem tab_row (h : S.TabFine m) {t : Tab} (ht : S.tabs[m]? = some t) (hk : t.block k ≠ 255) (hz : m.z ≠ .pawn) (hy : m.y = .pawn) (n : m.neat K X Y = true) :
    rowW S.claims m K k X Y = true ∧ rowB S.claims m K k X Y = true := by
  have r := tab_rows h ht hk K
  simp only [Key.neat, hy, ne_eq, not_true_eq_false, decide_false, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at n
  obtain ⟨n1, rfl⟩ := n
  rw [ite_eq_right hz] at r
  by_cases hx : m.x = .pawn
  · obtain rfl := n1.resolve_left (by simpa using hx)
    rw [ite_eq_left hx, Bool.and_eq_true] at r; exact r
  · rw [ite_eq_right hx, List.all_eq_true] at r
    have := r X (Square.mem_all X); rw [Bool.and_eq_true] at this; exact this

theorem hidden_black {C : Claims} (h : mem (hiddenQ m K k X Y) q = true) : q ≠ k ∧ mem (blackQ C m K k X Y) q = true := by
  simp only [hiddenQ, mem_less, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  refine ⟨fun e => h.2 e.symm, ?_⟩
  have h := h.1
  unfold blackQ
  split
  · simp
  · rename_i no; rw [ite_eq_right no] at h; simp only [mem_or, Bool.or_eq_true]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))

/-- What the rows of Black's man say when Black is to move. -/
theorem qb_row (h : m.y = .pawn → S.TabFine m) (h' : m.y ≠ .pawn → S.DuoFine m) (hz : m.z ≠ .pawn) (bare : m.bare = false) (hq : mem (S.claims.qb m K k X Y) q = true) :
    (q ≠ k → mem (blackQ S.claims m K k X Y) q = true) ∧ (q = k → (m.y = .pawn ∧ ∀ x ∈ like m.x, mem (S.claims.ab (m.alone x) K k) X = true) ∨ heir S.claims m K k X Y = true) := by
  have hidden : mem (hiddenQ m K k X Y) q = true → (q ≠ k → mem (blackQ S.claims m K k X Y) q = true) ∧ (q = k → (m.y = .pawn ∧ ∀ x ∈ like m.x, mem (S.claims.ab (m.alone x) K k) X = true) ∨ heir S.claims m K k X Y = true) :=
    fun hq => ⟨fun _ => (hidden_black hq).2, fun e => absurd e (hidden_black (C := S.claims) hq).1⟩
  have hq' := hq
  simp only [claims, qb, bare, Bool.false_eq_true, ite_false] at hq'
  split at hq'
  · simp at hq'
  · rename_i n
    have n : m.neat K X Y = true := by simpa using n
    split at hq'
    · rename_i hy
      unfold Duo.qb at hq'
      split at hq'
      · exact hidden hq'
      · rename_i d hd
        exact rowB_true (duo_rows (h' hy) hd K k X Y).2 hq
    · rename_i hy
      have hy : m.y = .pawn := by simpa using hy
      unfold Tab.qb at hq'
      split at hq'
      · exact hidden hq'
      · rename_i t ht
        split at hq'
        · exact hidden hq'
        · rename_i hk
          exact rowB_true (tab_row (h hy) ht hk hz hy n).2 hq

/-- **What a table claims that passes the check leads on to what the tables claim.** -/
theorem at_of (h : m.y = .pawn → S.TabFine m) (h' : m.y ≠ .pawn → S.DuoFine m) (h'' : S.WaitFine m) : S.claims.At S.claims m where
  whiteQ := by
    intro K k X Y q hz bare hq
    have hq' := hq
    simp only [claims, qw, bare, Bool.false_eq_true, ite_false] at hq'
    split at hq'
    · simp at hq'
    · rename_i n
      have n : m.neat K X Y = true := by simpa using n
      split at hq'
      · rename_i hy
        unfold Duo.qw at hq'
        split at hq'
        · simp at hq'
        · rename_i d hd
          exact rowW_true (duo_rows (h' hy) hd K k X Y).1 hq
      · rename_i hy
        have hy : m.y = .pawn := by simpa using hy
        unfold Tab.qw at hq'
        split at hq'
        · simp at hq'
        · rename_i t ht
          split at hq'
          · simp at hq'
          · rename_i hk
            exact rowW_true (tab_row (h hy) ht hk hz hy n).1 hq
  blackQ := fun hz bare ne hq => (qb_row h h' hz bare hq).1 ne
  gone := fun hz bare hq => (qb_row h h' hz bare hq).2 rfl
  whiteA := by
    intro K k X hz hy bare hX
    have hX' := hX
    simp only [claims, aw, bare, Bool.false_eq_true, ite_false, hz, hy, ne_eq, not_true_eq_false, or_self] at hX'
    unfold Tab.aw at hX'
    split at hX'
    · simp at hX'
    · rename_i t ht
      split at hX'
      · simp at hX'
      · rename_i hk
        have r := tab_rows (h hy) ht hk K
        rw [ite_eq_left hz] at r
        simp only [rowA, Bool.and_eq_true, Bool.or_eq_true, ne_zero_of_mem hX, Bool.false_eq_true, false_or] at r
        exact ⟨within_mem r.1.1 hX, within_mem r.1.2 hX⟩
  blackA := by
    intro K k X hz hy bare hX
    have hX' := hX
    have hidden : mem (hiddenA m K) X = true → mem (blackA S.claims m K k) X = true ∨ stuck m K k X = true := by
      intro h; left; unfold hiddenA at h; unfold blackA
      split
      · simp
      · rename_i no; rw [ite_eq_right no] at h; simp at h
    simp only [claims, ab, bare, Bool.false_eq_true, ite_false, hz, hy, ne_eq, not_true_eq_false, or_self] at hX'
    unfold Tab.ab at hX'
    split at hX'
    · exact hidden hX'
    · rename_i t ht
      split at hX'
      · exact hidden hX'
      · rename_i hk
        have r := tab_rows (h hy) ht hk K
        rw [ite_eq_left hz] at r
        simp only [rowA, Bool.and_eq_true, Bool.or_eq_true] at r
        have r := r.2.resolve_left (by simp [ne_zero_of_mem hX])
        by_cases hb : mem (blackA S.claims m K k) X = true
        · exact Or.inl hb
        · right
          have rest : mem (S.claims.ab m K k &&& ~~~blackA S.claims m K k) X = true := by simp only [mem_and, mem_not, hX, Bool.true_and]; simpa using hb
          rcases r with r | r
          · rw [ne_zero_of_mem rest] at r; cases r
          · exact List.all_eq_true.1 r X (mem_squares.2 rest)
  new := by
    intro t K k X hz hy bare hX
    simp only [claims, new, bare, Bool.false_eq_true, ite_false, hy, ne_eq, not_true_eq_false] at hX
    split at hX
    · rename_i hx
      split at hX
      · rename_i ht; simp only [mem_single, decide_eq_true_eq] at hX; subst hX; exact ht
      · simp at hX
    · rename_i hx
      obtain ⟨X', _, h'⟩ := mem_gather.1 hX
      split at h'
      · rename_i ht
        simp only [mem_single, decide_eq_true_eq] at h'; subst h'
        have n : m.neat K X' K = true := by simp [Key.neat, hx]
        simp only [claims, qw, bare, Bool.false_eq_true, ite_false, n, hy, ne_eq, not_true_eq_false]
        simpa using ht
      · simp at h'
  blackT := by
    intro K k X Y _ _ _ hX
    have hX : mem (S.tb m K k Y) X = true := hX
    cases hd : S.waits[m]? with
    | none => simp [tb, hd] at hX
    | some d =>
      have f := h'' d hd
      simp only [fineWait, Bool.and_eq_true, List.all_eq_true] at f
      have := (f K (Square.mem_all K) k (Square.mem_all k) Y (Square.mem_all Y)).2 X (mem_squares.2 hX)
      rwa [Bool.or_eq_true] at this
  whiteT := by
    intro K k X Y _ _ _ hX
    have hX : mem (S.tw m K k Y) X = true := hX
    cases hd : S.waits[m]? with
    | none => simp [tw, hd] at hX
    | some d =>
      have f := h'' d hd
      simp only [fineWait, Bool.and_eq_true, List.all_eq_true] at f
      exact (f K (Square.mem_all K) k (Square.mem_all k) Y (Square.mem_all Y)).1 X (mem_squares.2 hX)

end Shelf

end Solve
