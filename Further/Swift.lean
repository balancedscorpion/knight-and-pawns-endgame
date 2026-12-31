import Further.Shelf
import Further.Scene

/-!
# The same check, but quicker

Most rows are in the tables where Black has a queen or a knight and White has a man, too. `Shelf.rowW` and `Shelf.rowB` look for a table each time they need a word of it.
Here all tables that a table is compared with are looked up in advance (`Near`), and then there are only a few words to read for each row: `whiteX` and `blackX`.
What they say is never more than `whiteQ` and `blackQ` say (`whiteX_mem`, `blackX_mem`), and that is all the check needs.
-/

namespace Solve

open Scene

/-- The words of a table for one place of both kings. The one for White's man on `X` is the word with number `i + X`. -/
structure Row where
  a : ByteArray
  i : Nat
  deriving Inhabited

@[inline] def Row.get (r : Row) (X : Square) : UInt64 := rd8 r.a (r.i + X.val)

namespace Shelf

/-- White is to move. -/
def rowsW (S : Shelf) (n : Key) (K k : Square) : Row := match S.tabs[n]? with
  | none => ⟨.empty, 0⟩
  | some t => if t.block k = 255 then ⟨.empty, 0⟩ else ⟨t.w, (t.block k * 64 + K.val) * 64⟩

/-- White has one man besides his king (and he isn't alone). -/
def Big (n : Key) : Prop := n.x ≠ .pawn ∧ n.y = .pawn

variable {S : Shelf} {n m : Key} {K k X q s t : Square}

theorem Big.bare (h : Big n) : n.bare = false := by simp [Key.bare, h.1]
theorem Big.neat (h : Big n) : n.neat K X K = true := by simp [Key.neat, h.1]

theorem rd8_empty (i : Nat) : rd8 .empty i = 0 := by simp [rd8]

theorem rowsW_eq (h : Big n) : (S.rowsW n K k).get X = S.qw n K k X K := by
  have hy : ¬ n.y ≠ .pawn := by simp [h.2]
  rw [qw, h.bare, h.neat, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right hy, rowsW]
  cases e : S.tabs[n]? with
  | none => exact rd8_empty _
  | some t =>
    show Row.get (if t.block k = 255 then _ else _) X = if t.block k = 255 then _ else rd8 t.w (if n.x = .pawn then _ else _)
    split
    · exact rd8_empty _
    · rw [ite_eq_right h.1]; rfl

/-! ## Tables that have been looked up -/

@[noinline] def hiddenX (n : Key) (K k X : Square) : UInt64 := hiddenQ n K k X K
/-- What the table `t` for `n` says if Black is to move, White's man is on `X`, and Black has a man, too. -/
@[inline] def wordB (n : Key) (t : Option Tab) (K k X : Square) : UInt64 := match t with
  | none => hiddenX n K k X
  | some t => if t.block k = 255 then hiddenX n K k X else rd8 t.b (t.big K k X)
/-- The same if White is to move. -/
@[inline] def wordW (t : Option Tab) (K k X : Square) : UInt64 := match t with
  | none => 0
  | some t => if t.block k = 255 then 0 else rd8 t.w (t.big K k X)
/-- What the table `t` for `n` says if Black is to move and has only pawns. -/
@[inline] def smallB (n : Key) (t : Option Tab) (K k : Square) : UInt64 := match t with
  | none => hiddenA n K
  | some t => if t.block k = 255 then hiddenA n K else rd8 t.b (t.small K k)

theorem wordB_eq (h : Big n) : wordB n S.tabs[n]? K k X = S.qb n K k X K := by
  have hy : ¬ n.y ≠ .pawn := by simp [h.2]
  rw [qb, h.bare, h.neat, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right hy]
  cases S.tabs[n]? with
  | none => rfl
  | some t => show (if t.block k = 255 then _ else _) = if t.block k = 255 then _ else rd8 t.b (if n.x = .pawn then _ else _); rw [ite_eq_right h.1]; rfl
theorem wordW_eq (h : Big n) : wordW S.tabs[n]? K k X = S.qw n K k X K := by
  have hy : ¬ n.y ≠ .pawn := by simp [h.2]
  rw [qw, h.bare, h.neat, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right hy]
  cases S.tabs[n]? with
  | none => rfl
  | some t => show (if t.block k = 255 then _ else _) = if t.block k = 255 then _ else rd8 t.w (if n.x = .pawn then _ else _); rw [ite_eq_right h.1]
theorem smallB_eq (hx : n.x ≠ .pawn) (hy : n.y = .pawn) (hz : n.z = .pawn) : smallB n S.tabs[n]? K k = S.ab n K k := by
  rw [ab, show n.bare = false by simp [Key.bare, hx], ite_eq_right (by decide), ite_eq_right (by simp [hy, hz])]
  cases S.tabs[n]? <;> rfl

/-- Black has a man, and White has only pawns, or not even that (`bare`). -/
structure Lone where
  bare : Bool
  tab : Option Tab
  deriving Inhabited
def lone (S : Shelf) (n : Key) : Lone := ⟨n.bare, S.tabs[n]?⟩
/-- White is to move. -/
@[inline] def Lone.w (e : Lone) (K k : Square) : UInt64 := if e.bare then all else match e.tab with
  | none => 0
  | some t => if t.block k = 255 then 0 else rd8 t.w (t.small K k)

theorem lone_eq (hx : n.x = .pawn) (hy : n.y = .pawn) : (S.lone n).w K k = S.qw n K k K K := by
  rw [qw, show n.neat K K K = true by simp [Key.neat], ite_eq_right (c := true = false) (by decide), ite_eq_right (c := n.y ≠ .pawn) (by simp [hy])]
  show (if n.bare then _ else _) = _
  congr 1
  show (match S.tabs[n]? with | none => _ | some t => _) = _
  cases S.tabs[n]? with
  | none => rfl
  | some t => show (if t.block k = 255 then _ else _) = if t.block k = 255 then _ else rd8 t.w (if n.x = .pawn then _ else _); rw [ite_eq_left hx]

/-- Somebody goes to the square `to`, and after that the table for `key` says what holds. -/
structure Go where
  to : Square
  key : Key
  tab : Option Tab
  deriving Inhabited
def go (S : Shelf) (t : Square) (n : Key) : Go := ⟨t, n, S.tabs[n]?⟩

theorem mem_menOf (h : Big m) : mem (menOf m K k X K) t = (mem (m.V ||| m.O) t || mem (single K ||| single k ||| single X) t) := by
  unfold menOf; rw [ite_eq_right h.1, ite_eq_left h.2, UInt64.or_zero]; simp only [mem_or, Bool.or_assoc]
theorem menOf_big (h : Big m) : menOf m K k X K = m.V ||| m.O ||| single K ||| single k ||| single X := by
  unfold menOf; rw [ite_eq_right h.1, ite_eq_left h.2, UInt64.or_zero]

theorem rank_up {f : Int} (h : s.step (f, 1) = some t) : t.rank = s.rank + 1 := by
  rw [step_iff] at h; have := h.2; omega

/-! ## White is to move -/

/-- Where White's king can go from `K`. -/
def kingsAt (S : Shelf) (m : Key) (K : Square) : List Go := (nbrs[K].filter fun t => !mem m.V t).map fun t => S.go t (m.hit t)

/-- A way of White's man: where to, the squares before that, all of them together, and the table after that if he takes a pawn there. -/
structure Trip where
  to : Square
  mid : UInt64
  path : UInt64
  hit : Option Go
/-- Where White's man can go from `X`. -/
def trips (S : Shelf) (m : Key) (X : Square) : List Trip :=
  ((rides m.x (m.V ||| m.O) X).filter fun e => !mem m.V e.1).map fun e => ⟨e.1, e.2, e.2 ||| single e.1, if mem m.O e.1 then some (S.go e.1 (m.hit e.1)) else none⟩

/-- The moves of a white pawn that isn't on the last but one rank: one square, two squares (and the square between), taking a pawn, taking Black's man. -/
structure OutAt where
  one : Option Go
  two : Option (Square × Go)
  hits : List Go
  takes : List (Square × List (Key × Option Tab))
def outAt (S : Shelf) (m : Key) (s : Square) : OutAt :=
  let to := [((-1 : Int), (1 : Int)), (1, 1)].filterMap s.step
  { one := match s.step (0, 1) with
      | none => none
      | some t => if mem (m.V ||| m.O) t then none else some (S.go t (m.pawn s t))
    two := if s.rank = 1 then match s.step (0, 1), s.step (0, 2) with
        | some u, some t => if mem (m.V ||| m.O) u || mem (m.V ||| m.O) t then none else some (u, S.go t (m.pawn s t))
        | _, _ => none
      else none
    hits := (to.filter fun t => mem m.O t).map fun t => S.go t (m.pawn s t)
    takes := (to.filter fun t => !mem (m.V ||| m.O) t).map fun t => (t, (like m.x).map fun x => ((m.pawn s t).alone x, S.tabs[(m.pawn s t).alone x]?)) }

/-- Black holds against every move of this pawn. -/
@[inline] def outX (o : OutAt) (K k X : Square) : UInt64 :=
  let men := single K ||| single k ||| single X
  (match o.one with | none => all | some g => if mem men g.to then all else single g.to ||| wordB g.key g.tab K k X) &&&
  (match o.two with | none => all | some (u, g) => if mem men u || mem men g.to then all else single u ||| single g.to ||| wordB g.key g.tab K k X) &&&
  every (fun g => wordB g.key g.tab K k X) o.hits all &&&
  every (fun e => if mem men e.1 || e.2.all (fun n => mem (smallB n.1 n.2 K k) X) then all else ~~~single e.1) o.takes all

/-- On which squares of Black's man does every one of these moves of White lead to a scene where the tables say that Black holds? (`own`: the table itself) -/
@[inline] def whiteX (S : Shelf) (m : Key) (own : Option Tab) (kings : List Go) (trips : List Trip) (outs : List OutAt) (last : List Square) (K k X : Square) : UInt64 :=
  let stop := single K ||| single k
  let a := every (fun e => if mem near[k] e.to || e.to = X then all else after (wordB e.key e.tab e.to k X) k e.to) kings all
  let a := every (fun e => if e.path &&& stop != 0 then all else
    e.mid ||| after (match e.hit with | some g => wordB g.key g.tab K k e.to | none => wordB m own K k e.to) k e.to) trips a
  let a := every (fun o => outX o K k X) outs a
  every (pawnQ S.claims m K k X K) last a

/-- On which squares of his man isn't Black in check? `ways`: where White's man gets to, `reach`: all these squares, `seen`: White's pawns attack Black's king -/
@[inline] def quietX (seen : Bool) (ways : List (Square × UInt64)) (reach : UInt64) (K k : Square) : UInt64 :=
  if seen then 0 else if mem reach k then cover ways (single K) k else all
def reachOf (ways : List (Square × UInt64)) : UInt64 := gather (fun e => single e.1) ways

/-! ## Black is to move -/

/-- Where Black's king can go from `k`. -/
def stepsAt (S : Shelf) (m : Key) (k : Square) : List Go := (nbrs[k].filter fun t => !mem m.O t).map fun t => S.go t (m.lose t)

/-- The moves of a black pawn: one square, two squares (and the square between), taking a pawn, taking White's man. -/
structure PushAt where
  one : Option Go
  two : Option (Square × Go)
  hits : List Go
  man : List (Square × Lone)
def pushAt (S : Shelf) (m : Key) (s : Square) : PushAt :=
  let to := [((-1 : Int), (-1 : Int)), (1, -1)].filterMap s.step
  { one := match s.step (0, -1) with
      | none => none
      | some t => if mem (m.V ||| m.O) t then none else some (S.go t (m.push s t))
    two := match s.step (0, -1), s.step (0, -2) with
      | some t, some u => if mem (m.V ||| m.O) t || s.rank ≠ 6 || mem (hitsW m.V) t || mem (m.V ||| m.O) u then none else some (t, S.go u (m.push s u))
      | _, _ => none
    hits := (to.filter fun t => mem m.V t).map fun t => S.go t ((m.lose t).push s t)
    man := to.map fun t => (t, S.lone ((m.left .pawn).push s t)) }

@[inline] def pushX (o : PushAt) (K k X : Square) : UInt64 :=
  let men := single K ||| single k ||| single X
  (match o.one with | none => 0 | some g => if mem men g.to then 0 else less (wordW g.tab K k X) g.to) |||
  (match o.two with | none => 0 | some (t, g) => if mem men t || mem men g.to then 0 else less (less (wordW g.tab K k X) t) g.to) |||
  gather (fun g => if g.to = X then 0 else wordW g.tab K k X) o.hits |||
  gather (fun e => if e.1 = X then e.2.w K k else 0) o.man

/-- On which squares of his man does one of these moves lead Black to a scene that the tables claim? As soon as `need` is covered, the search is over. -/
@[inline] def blackX (m : Key) (own : Option Tab) (kings : List Go) (bare : Lone) (takes : List Go) (pushes : List PushAt) (K k X : Square) (need : UInt64) : UInt64 :=
  let men := m.V ||| m.O ||| single K ||| single k ||| single X
  let far := near[K] ||| single K
  let a := match own with | none => 0 | some t => leads m.z men (wordW (some t) K k X &&& ~~~men)
  if need &&& ~~~a == 0 then a else
  let a := kings.foldl (fun a e => if mem far e.to || e.to = X then a else a ||| less (wordW e.tab K e.to X) e.to) a
  if need &&& ~~~a == 0 then a else
  let a := a ||| sees m.z men K
  let a := if mem near[k] X && !mem (m.O ||| far) X then a ||| less (bare.w K X) X else a
  let a := if mem (bare.w K k) X then a ||| sees m.z men X else a
  let a := takes.foldl (fun a e => if e.to ≠ X ∧ mem (wordW e.tab K k X) e.to = true then a ||| sees m.z men e.to else a) a
  if need &&& ~~~a == 0 then a else
  a ||| (gather (fun o => pushX o K k X) pushes ||| stays m men K X K)

/-! ## A whole table -/

/-- Everything that the rows of the table for `m` are compared with. -/
structure Near where
  own : Option Tab
  kings : Vector (List Go) 64
  ways : Vector (List (Square × UInt64)) 64
  reach : Vector UInt64 64
  trips : Vector (List Trip) 64
  outs : List OutAt
  last : List Square
  steps : Vector (List Go) 64
  bare : Lone
  takes : List Go
  pushes : List PushAt
  gone : List (Key × Option Tab)
  /-- The queens on the first rank, and the table where this one is Black's man. -/
  next : List (Square × Key × Option Tab)

def nearby (S : Shelf) (m : Key) : Near where
  own := S.tabs[m]?
  kings := Vector.ofFn fun (K : Square) => S.kingsAt m K
  ways := Vector.ofFn fun (X : Square) => rides m.x (m.V ||| m.O) X
  reach := Vector.ofFn fun (X : Square) => reachOf (rides m.x (m.V ||| m.O) X)
  trips := Vector.ofFn fun (X : Square) => S.trips m X
  outs := ((squares m.V).filter fun s => s.rank ≠ 6).map fun s => S.outAt m s
  last := (squares m.V).filter fun s => s.rank = 6
  steps := Vector.ofFn fun (k : Square) => S.stepsAt m k
  bare := S.lone (m.left .pawn)
  takes := (squares m.V).map fun t => S.go t (m.lose t)
  pushes := (squares m.O).map fun s => S.pushAt m s
  gone := (like m.x).map fun x => (m.alone x, S.tabs[m.alone x]?)
  next := (squares m.stay).map fun v => (v, m.next v, S.tabs[m.next v]?)

/-- All rows of such a table. -/
def fineBig (S : Shelf) (m : Key) (t : Tab) : Bool :=
  let N := S.nearby m
  let seen := hitsW m.V
  let hits := hitsB m.O
  Square.all.all fun k => t.block k = 255 || Square.all.all fun K =>
    let kings := N.kings[K]
    let steps := N.steps[k]
    let gone := N.gone.foldl (fun a e => a &&& smallB e.1 e.2 K k) all
    Square.all.all fun X =>
      (let w := wordW N.own K k X;
        w == 0 || (within w (quietX (mem seen k) N.ways[X] N.reach[X] K k) && within w (whiteX S m N.own kings N.trips[X] N.outs N.last K k X))) &&
      (let b := wordB m N.own K k X;
        b == 0 || ((mem hits K || within (less b k) (blackX m N.own steps N.bare N.takes N.pushes K k X (less b k))) && (mem b k == false || mem gone X || N.next.any fun e => mem (wordB e.2.1 e.2.2 K k X) e.1)))

/-! ## It says no more than the slow check -/

theorem mem_foldl_and {α : Type} {f : α → UInt64} {q : Square} : ∀ {l : List α} {a : UInt64}, mem (l.foldl (fun a x => a &&& f x) a) q = true → mem a q = true ∧ ∀ e ∈ l, mem (f e) q = true
  | [], a, h => ⟨h, by simp⟩
  | e :: l, a, h => by
    obtain ⟨h1, h2⟩ := mem_foldl_and (l := l) h
    rw [mem_and, Bool.and_eq_true] at h1
    exact ⟨h1.1, fun e' he => (List.mem_cons.1 he).elim (fun e => e ▸ h1.2) (h2 e')⟩

/-- Step by step something is added to a word. Then each of its squares was there at the beginning, or it came with a step. -/
theorem mem_foldl_add {α : Type} {f : UInt64 → α → UInt64} {P : α → Prop} {q : Square} : ∀ {l : List α} {a : UInt64}, (∀ a e, e ∈ l → mem (f a e) q = true → mem a q = true ∨ P e) →
    mem (l.foldl f a) q = true → mem a q = true ∨ ∃ e ∈ l, P e
  | [], a, _, h => Or.inl h
  | e :: l, a, st, h => by
    rcases mem_foldl_add (l := l) (fun a e' he => st a e' (List.mem_cons_of_mem _ he)) h with h | ⟨e', he, h⟩
    · exact (st a e (by simp) h).imp id fun h => ⟨e, by simp, h⟩
    · exact Or.inr ⟨e', List.mem_cons_of_mem _ he, h⟩

theorem mem_if_or {p : Prop} [Decidable p] {a b : UInt64} (h : mem (if p then a else a ||| b) q = true) : mem a q = true ∨ mem b q = true := by
  split at h
  · exact Or.inl h
  · rw [mem_or, Bool.or_eq_true] at h; exact h

theorem like_pawn {x y : Kind} (h : x ≠ .pawn) (hy : y ∈ like x) : y ≠ .pawn := by
  cases x <;> cases y <;> simp_all [like]

theorem outX_mem (h : Big m) (hs : s.rank ≠ 6) (hq : mem (outX (S.outAt m s) K k X) q = true) : mem (pawnQ S.claims m K k X K s) q = true := by
  simp only [outX, mem_and, Bool.and_eq_true] at hq
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hq
  have big : ∀ t, Big (m.pawn s t) := fun t => h
  simp only [pawnQ, mem_and, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, mem_every_of (mem_all q) fun t ht => ?_⟩
  · simp only [outAt] at h1
    cases e : s.step (0, 1) with
    | none => simp
    | some t =>
      have r := rank_up e
      simp only [e] at h1 ⊢
      rw [mem_menOf h]
      by_cases o : mem (m.V ||| m.O) t = true
      · simp [o]
      · rw [ite_eq_right o] at h1
        have o : mem (m.V ||| m.O) t = false := by simpa using o
        rw [o, Bool.false_or]
        dsimp only [go] at h1
        by_cases c : mem (single K ||| single k ||| single X) t = true
        · rw [ite_eq_left c]; simp
        · rw [ite_eq_right c] at h1 ⊢
          rw [ite_eq_right (by omega)]
          rw [wordB_eq (big t)] at h1; exact h1
  · by_cases r1 : s.rank = 1
    · simp only [outAt, r1, ite_true] at h2 ⊢
      cases e : s.step (0, 1) with
      | none => simp
      | some u =>
        cases e' : s.step (0, 2) with
        | none => simp
        | some t =>
          simp only [e, e'] at h2 ⊢
          rw [mem_menOf h, mem_menOf h]
          by_cases o : (mem (m.V ||| m.O) u || mem (m.V ||| m.O) t) = true
          · rw [Bool.or_eq_true] at o; rcases o with o | o <;> simp [o]
          · rw [ite_eq_right o] at h2
            have o : (mem (m.V ||| m.O) u || mem (m.V ||| m.O) t) = false := by simpa using o
            rw [Bool.or_eq_false_iff] at o
            rw [o.1, o.2, Bool.false_or, Bool.false_or]
            dsimp only [go] at h2
            by_cases c : (mem (single K ||| single k ||| single X) u || mem (single K ||| single k ||| single X) t) = true
            · rw [ite_eq_left c]; simp
            · rw [ite_eq_right c] at h2 ⊢
              rw [wordB_eq (big t)] at h2; exact h2
    · rw [ite_eq_right r1]; simp
  · have r : t.rank = s.rank + 1 := by
      obtain ⟨d, hd, st⟩ := List.mem_filterMap.1 ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> exact rank_up st
    by_cases ho : mem m.O t = true
    · rw [ite_eq_left ho, ite_eq_right (by omega)]
      have := (mem_every h3).2 (S.go t (m.pawn s t)) (List.mem_map.2 ⟨t, List.mem_filter.2 ⟨ht, ho⟩, rfl⟩)
      dsimp only [go] at this
      rw [wordB_eq (big t)] at this; exact this
    · rw [ite_eq_right ho, mem_menOf h]
      by_cases o : mem (m.V ||| m.O) t = true
      · simp [o]
      · have o' : mem (m.V ||| m.O) t = false := by simpa using o
        have h5 := (mem_every h4).2 (t, (like m.x).map fun x => ((m.pawn s t).alone x, S.tabs[(m.pawn s t).alone x]?)) (List.mem_map.2 ⟨t, List.mem_filter.2 ⟨ht, by rw [o']; rfl⟩, rfl⟩)
        rw [o', Bool.false_or]
        dsimp only at h5
        by_cases c : mem (single K ||| single k ||| single X) t = true
        · rw [ite_eq_left c]; exact mem_all q
        · rw [ite_eq_right c]
          rw [mem_or, Bool.or_eq_true]
          by_cases qt : t = q
          · right
            subst qt
            split at h5
            · rename_i hw
              have hw := (Bool.or_eq_true _ _ ▸ hw).resolve_left c
              have : noQueen S.claims m K k X s t = true := by
                unfold noQueen
                rw [ite_eq_right (by simp [h.2]), ite_eq_left (by omega), List.all_eq_true]
                intro x hx
                have := List.all_eq_true.1 hw _ (List.mem_map.2 ⟨x, hx, rfl⟩)
                dsimp only at this
                rw [smallB_eq (n := (m.pawn s t).alone x) (like_pawn h.1 hx) h.2 rfl] at this
                exact this
              rw [ite_eq_left this]; simp
            · simp at h5
          · left; simp [qt]

/-- `whiteX` never says more than `whiteQ`. -/
theorem whiteX_mem (h : Big m) (hq : mem (whiteX S m S.tabs[m]? (S.kingsAt m K) (S.trips m X) (((squares m.V).filter fun s => s.rank ≠ 6).map fun s => S.outAt m s)
    ((squares m.V).filter fun s => s.rank = 6) K k X) q = true) : mem (whiteQ S.claims m K k X K) q = true := by
  simp only [whiteX] at hq
  obtain ⟨hq, last⟩ := mem_every hq
  obtain ⟨hq, outs⟩ := mem_every hq
  obtain ⟨hq, man⟩ := mem_every hq
  obtain ⟨_, kings⟩ := mem_every hq
  unfold whiteQ
  refine mem_every_of ?_ fun s hs => ?_
  · simp only [ite_eq_right h.1, ite_eq_left h.2]
    refine mem_every_of (mem_every_of (mem_all q) fun t ht => ?_) fun e he => ?_
    · by_cases c : (mem near[k] t || mem m.V t) = true
      · rw [ite_eq_left (by simp only [c, Bool.true_or])]; exact mem_all q
      · have c : (mem near[k] t || mem m.V t) = false := by simpa using c
        have c' := Bool.or_eq_false_iff.1 c
        have := kings (S.go t (m.hit t)) (List.mem_map.2 ⟨t, List.mem_filter.2 ⟨ht, by rw [c'.2]; rfl⟩, rfl⟩)
        dsimp only [go] at this
        by_cases ex : t = X
        · rw [ite_eq_left (by rw [decide_eq_true h.1, decide_eq_true ex]; simp only [Bool.and_self, Bool.or_true, Bool.true_or])]; exact mem_all q
        · simp only [c'.1, c'.2, ex, h.2, ne_eq, not_true_eq_false, decide_false, Bool.and_false, Bool.or_false, Bool.false_and, Bool.false_eq_true, ite_false] at this ⊢
          rw [wordB_eq (show Big (m.hit t) from h)] at this; exact this
    · by_cases c : (decide (e.1 = K) || decide (e.1 = k) || mem m.V e.1 || mem e.2 K || mem e.2 k) = true
      · rw [ite_eq_left (by simp only [c, Bool.true_or])]; exact mem_all q
      · have c : (decide (e.1 = K) || decide (e.1 = k) || mem m.V e.1 || mem e.2 K || mem e.2 k) = false := by simpa using c
        have c' := c
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at c'
        have := man _ (List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, by rw [c'.1.1.2]; rfl⟩, rfl⟩)
        dsimp only at this
        rw [ite_eq_right (by
          rw [bne_iff_ne, Classical.not_not]
          refine word_ext fun u => ?_
          rw [mem_and, mem_or, mem_or, mem_single, mem_single, mem_single, mem_zero]
          by_cases u1 : K = u
          · subst u1; simp [c'.1.2, c'.1.1.1.1]
          · by_cases u2 : k = u
            · subst u2; simp [c'.2, c'.1.1.1.2]
            · simp [u1, u2])] at this
        simp only [c, h.2, ne_eq, not_true_eq_false, decide_false, Bool.false_and, Bool.or_false, Bool.false_eq_true, ite_false]
        by_cases ho : mem m.O e.1 = true
        · rw [ite_eq_left ho] at this
          dsimp only [go] at this
          rw [wordB_eq (show Big (m.hit e.1) from h)] at this; exact this
        · rw [ite_eq_right ho] at this
          have e' : m.hit e.1 = m := by
            have : Scene.less m.O e.1 = m.O := word_ext fun u => by
              rw [mem_less]
              by_cases eu : e.1 = u
              · subst eu; simp at ho; simp [ho]
              · simp [eu]
            show { m with O := Scene.less m.O e.1 } = m; rw [this]
          dsimp only at this
          rw [wordB_eq h] at this; rw [e']; exact this
  · by_cases r : s.rank = 6
    · exact last s (List.mem_filter.2 ⟨hs, by simp [r]⟩)
    · exact outX_mem h r (outs _ (List.mem_map.2 ⟨s, List.mem_filter.2 ⟨hs, by simp [r]⟩, rfl⟩))

theorem quietX_mem (h : Big m) (hq : mem (quietX (mem (hitsW m.V) k) (rides m.x (m.V ||| m.O) X) (reachOf (rides m.x (m.V ||| m.O) X)) K k) q = true) :
    mem (quietQ m K k X K) q = true := by
  unfold quietX at hq
  unfold quietQ
  rw [ite_eq_right h.1, ite_eq_left h.2, ite_eq_left h.2, UInt64.or_zero]
  split at hq
  · simp at hq
  · rename_i no
    rw [ite_eq_right no, mem_and, mem_all, Bool.and_true]
    split at hq
    · exact hq
    · rename_i no
      refine mem_every_of (mem_all q) fun e he => ?_
      rw [ite_eq_right]
      · exact mem_all q
      · intro c
        rw [Bool.and_eq_true, decide_eq_true_eq] at c
        exact no (mem_gather.2 ⟨e, he, by rw [c.1]; simp⟩)

theorem mem_whites (h : Big m) : mem (whites m X K) t = (mem m.V t || decide (X = t)) := by
  unfold whites; rw [ite_eq_right h.1, ite_eq_left h.2, UInt64.or_zero, mem_or, mem_single]

/-- White's man is taken. -/
theorem lost_X {α : Type} (h : Big m) {f : Key → Square → Square → α} : lost m K X K X f = f (m.left .pawn) K K := by
  unfold lost; rw [ite_eq_left ⟨h.1, rfl⟩, h.2]
/-- Nothing or a pawn is taken. -/
theorem lost_other {α : Type} (h : Big m) (ne : t ≠ X) {f : Key → Square → Square → α} : lost m K X K t f = f (m.lose t) X K := by
  unfold lost; rw [ite_eq_right (fun e => ne e.2), ite_eq_right (fun e => e.1 h.2)]

theorem pushX_mem (h : Big m) (hq : mem (pushX (S.pushAt m s) K k X) q = true) : mem (pushQ S.claims m K k X K (menOf m K k X K) s) q = true := by
  have big : ∀ t, Big (m.push s t) := fun t => h
  have big' : ∀ t, Big ((m.lose t).push s t) := fun t => h
  dsimp only [pushX] at hq
  rw [mem_or, Bool.or_eq_true, mem_or, Bool.or_eq_true, mem_or, Bool.or_eq_true] at hq
  rw [pushQ, mem_or, Bool.or_eq_true]
  rcases hq with ((h1 | h2) | h3) | h4
  · left
    simp only [pushAt] at h1
    cases e : s.step (0, -1) with
    | none => simp [e] at h1
    | some t =>
      simp only [e] at h1 ⊢
      by_cases c : mem (m.V ||| m.O) t = true
      · rw [ite_eq_left c] at h1; simp at h1
      · rw [ite_eq_right c] at h1
        dsimp only [go] at h1
        by_cases c' : mem (single K ||| single k ||| single X) t = true
        · rw [ite_eq_left c'] at h1; simp at h1
        · rw [ite_eq_right c'] at h1
          rw [ite_eq_right (by rw [mem_menOf h, Bool.or_eq_true]; exact fun o => o.elim c c'), mem_or, Bool.or_eq_true]
          left; rw [wordW_eq (big t)] at h1; exact h1
  · left
    simp only [pushAt] at h2
    cases e : s.step (0, -1) with
    | none => simp [e] at h2
    | some t =>
      cases e' : s.step (0, -2) with
      | none => simp [e, e'] at h2
      | some u =>
        simp only [e, e'] at h2 ⊢
        by_cases c : (mem (m.V ||| m.O) t || decide (s.rank ≠ 6) || mem (hitsW m.V) t || mem (m.V ||| m.O) u) = true
        · rw [ite_eq_left c] at h2; simp at h2
        · rw [ite_eq_right c] at h2
          dsimp only [go] at h2
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, ne_eq, Classical.not_not] at c
          obtain ⟨⟨⟨c2, c3⟩, c4⟩, c5⟩ := c
          by_cases c' : (mem (single K ||| single k ||| single X) t || mem (single K ||| single k ||| single X) u) = true
          · rw [ite_eq_left c'] at h2; simp at h2
          · rw [ite_eq_right c'] at h2
            rw [Bool.or_eq_true, not_or] at c'
            rw [ite_eq_right (by rw [mem_menOf h, Bool.or_eq_true]; exact fun o => o.elim c2 c'.1), mem_or, Bool.or_eq_true]
            right
            rw [ite_eq_left ⟨c3, by simpa using c4⟩, ite_eq_right (by rw [mem_menOf h, Bool.or_eq_true]; exact fun o => o.elim c5 c'.2)]
            rw [wordW_eq (big u)] at h2; exact h2
  · right
    obtain ⟨e, he, h3⟩ := mem_gather.1 h3
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
    obtain ⟨ht, hv⟩ := List.mem_filter.1 ht
    change mem (if t = X then 0 else wordW S.tabs[(m.lose t).push s t]? K k X) q = true at h3
    by_cases ex : t = X
    · simp [ex] at h3
    · rw [ite_eq_right ex] at h3
      refine mem_gather.2 ⟨t, ht, ?_⟩
      rw [ite_eq_left (by rw [mem_whites h, hv]; rfl), lost_other h ex]
      rw [wordW_eq (big' t)] at h3; exact h3
  · right
    obtain ⟨e, he, h4⟩ := mem_gather.1 h4
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
    change mem (if t = X then (S.lone ((m.left .pawn).push s t)).w K k else 0) q = true at h4
    by_cases ex : t = X
    · subst ex
      rw [ite_eq_left rfl, lone_eq rfl rfl] at h4
      refine mem_gather.2 ⟨t, ht, ?_⟩
      rw [ite_eq_left (by rw [mem_whites h]; simp), lost_X h]
      exact h4
    · simp [ex] at h4

theorem king_move (ht : t ∈ nbrs[k]) (c : (mem m.O t || mem near[K] t || decide (t = K)) = false) (hw : mem (less (lost m K X K t fun m X Y => S.claims.qw m K t X Y) t) q = true) :
    mem (gather (kingQ S.claims m K X K) nbrs[k]) q = true := by
  refine mem_gather.2 ⟨t, ht, ?_⟩
  unfold kingQ
  rw [ite_eq_right (by rw [c]; decide)]; exact hw

theorem take_move (ht : mem (whites m X K) t = true) (hs : mem (sees m.z (menOf m K k X K) t) q = true)
    (hl : mem (lost m K X K t fun m X Y => S.claims.qw m K k X Y) t = true) :
    mem (gather (takeQ S.claims m K k X K (menOf m K k X K)) (squares (whites m X K))) q = true := by
  refine mem_gather.2 ⟨t, mem_squares.2 ht, ?_⟩
  unfold takeQ; rw [ite_eq_left hl]; exact hs

/-- `blackX` never says more than `blackQ`. -/
theorem blackX_mem (h : Big m) {need : UInt64} (hq : mem (blackX m S.tabs[m]? (S.stepsAt m k) (S.lone (m.left .pawn)) ((squares m.V).map fun t => S.go t (m.lose t))
    ((squares m.O).map fun s => S.pushAt m s) K k X need) q = true) : mem (blackQ S.claims m K k X K) q = true := by
  have big : ∀ t, Big (m.lose t) := fun t => h
  unfold blackQ
  split
  · exact mem_all q
  unfold blackX at hq
  simp only [← menOf_big h] at hq
  simp only [mem_or, Bool.or_eq_true]
  -- his man moves
  have h1 : ∀ {o : Option Tab}, o = S.tabs[m]? → mem (match o with | none => 0 | some t => leads m.z (menOf m K k X K) (wordW (some t) K k X &&& ~~~menOf m K k X K)) q = true →
      mem (leads m.z (menOf m K k X K) (S.claims.qw m K k X K &&& ~~~menOf m K k X K)) q = true := fun {o} e hq => by
    have w : wordW o K k X = S.claims.qw m K k X K := by rw [e]; exact wordW_eq h
    cases o with
    | none => simp at hq
    | some t => rw [← w]; exact hq
  have h1 := h1 rfl
  generalize (match S.tabs[m]? with | none => 0 | some t => leads m.z (menOf m K k X K) (wordW (some t) K k X &&& ~~~menOf m K k X K)) = a at hq h1
  split at hq
  · exact Or.inl (Or.inl (Or.inl (Or.inr (h1 hq))))
  -- his king moves
  have h2 : ∀ {b : UInt64}, b = (S.stepsAt m k).foldl (fun a e => if (mem (near[K] ||| single K) e.to || decide (e.to = X)) = true then a else a ||| less (wordW e.tab K e.to X) e.to) a →
      mem b q = true → mem a q = true ∨ mem (gather (kingQ S.claims m K X K) nbrs[k]) q = true := fun e hb => by
    rw [e] at hb
    refine (mem_foldl_add (P := fun _ => mem (gather (kingQ S.claims m K X K) nbrs[k]) q = true) (fun a e he hs => ?_) hb).imp id fun ⟨_, _, h⟩ => h
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
    obtain ⟨ht, no⟩ := List.mem_filter.1 ht
    change mem (if (mem (near[K] ||| single K) t || decide (t = X)) = true then a else a ||| less (wordW S.tabs[m.lose t]? K t X) t) q = true at hs
    split at hs
    · exact Or.inl hs
    · rename_i c
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, mem_or, mem_single] at c
      rw [mem_or, Bool.or_eq_true] at hs
      refine hs.imp id fun hs => king_move ht ?_ ?_
      · have c1 := c.1.1; have c2 := c.1.2; simp at no c1; simp [no, c1, Ne.symm c2]
      · rw [lost_other h c.2]; rw [wordW_eq (big t)] at hs; exact hs
  have h2 := h2 rfl
  generalize (S.stepsAt m k).foldl (fun a e => if (mem (near[K] ||| single K) e.to || decide (e.to = X)) = true then a else a ||| less (wordW e.tab K e.to X) e.to) a = b at hq h2
  let Q : Prop := ((((mem (sees m.z (menOf m K k X K) K) q = true ∨ mem (gather (kingQ S.claims m K X K) nbrs[k]) q = true) ∨
      mem (leads m.z (menOf m K k X K) (S.claims.qw m K k X K &&& ~~~menOf m K k X K)) q = true) ∨
    mem (gather (takeQ S.claims m K k X K (menOf m K k X K)) (squares (whites m X K))) q = true) ∨
    mem (gather (pushQ S.claims m K k X K (menOf m K k X K)) (squares m.O)) q = true) ∨
    mem (stays m (menOf m K k X K) K X K) q = true
  show Q
  have done : mem b q = true → Q := fun hb => (h2 hb).elim (fun ha => Or.inl (Or.inl (Or.inl (Or.inr (h1 ha))))) fun hk => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hk))))
  split at hq
  · exact done hq
  -- somebody takes something
  have h3 : ∀ {c : UInt64}, c = (((squares m.V).map fun t => S.go t (m.lose t)).foldl (fun a e => if e.to ≠ X ∧ mem (wordW e.tab K k X) e.to = true then a ||| sees m.z (menOf m K k X K) e.to else a)
      (if mem ((S.lone (m.left .pawn)).w K k) X = true then
        (if (mem near[k] X && !mem (m.O ||| (near[K] ||| single K)) X) = true then (b ||| sees m.z (menOf m K k X K) K) ||| less ((S.lone (m.left .pawn)).w K X) X else b ||| sees m.z (menOf m K k X K) K) |||
          sees m.z (menOf m K k X K) X
      else if (mem near[k] X && !mem (m.O ||| (near[K] ||| single K)) X) = true then (b ||| sees m.z (menOf m K k X K) K) ||| less ((S.lone (m.left .pawn)).w K X) X else b ||| sees m.z (menOf m K k X K) K)) →
      mem c q = true → Q := fun e hc => by
    rw [e] at hc
    rcases mem_foldl_add (P := fun _ => mem (gather (takeQ S.claims m K k X K (menOf m K k X K)) (squares (whites m X K))) q = true) (fun a e he hs => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
        change mem (if t ≠ X ∧ mem (wordW S.tabs[m.lose t]? K k X) t = true then a ||| sees m.z (menOf m K k X K) t else a) q = true at hs
        split at hs
        · rename_i c
          rw [mem_or, Bool.or_eq_true] at hs
          refine hs.imp id fun hs => take_move (t := t) (by rw [mem_whites h, mem_squares.1 ht]; rfl) hs ?_
          rw [lost_other h c.1]
          have := c.2
          rw [wordW_eq (big t)] at this; exact this
        · exact Or.inl hs) hc with hc | ⟨_, _, hc⟩
    · have king : mem (if (mem near[k] X && !mem (m.O ||| (near[K] ||| single K)) X) = true then (b ||| sees m.z (menOf m K k X K) K) ||| less ((S.lone (m.left .pawn)).w K X) X
          else b ||| sees m.z (menOf m K k X K) K) q = true → Q := fun hc => by
        split at hc
        · rename_i c
          rw [mem_or, Bool.or_eq_true, mem_or, Bool.or_eq_true] at hc
          rcases hc with (hc | hc) | hc
          · exact done hc
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hc))))
          · refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (king_move (t := X) ?_ ?_ ?_)))))
            · rw [get_nbrs]; exact mem_near.1 (Bool.and_eq_true _ _ ▸ c).1
            · have := (Bool.and_eq_true _ _ ▸ c).2
              simp only [mem_or, mem_single, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at this
              exact Bool.or_eq_false_iff.2 ⟨Bool.or_eq_false_iff.2 ⟨this.1, this.2.1⟩, decide_eq_false (Ne.symm this.2.2)⟩
            · rw [lost_X h]; rw [lone_eq rfl rfl] at hc; exact hc
        · rw [mem_or, Bool.or_eq_true] at hc
          exact hc.elim done fun hc => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hc))))
      split at hc
      · rename_i c
        rw [mem_or, Bool.or_eq_true] at hc
        refine hc.elim king fun hc => Or.inl (Or.inl (Or.inr (take_move (by rw [mem_whites h]; simp) hc ?_)))
        rw [lost_X h]; rw [lone_eq rfl rfl] at c; exact c
      · exact king hc
    · exact Or.inl (Or.inl (Or.inr hc))
  rcases mem_if_or hq with hq | hq
  · exact h3 rfl hq
  rw [mem_or, Bool.or_eq_true] at hq
  rcases hq with hq | hq
  · left; right
    obtain ⟨o, ho, h1⟩ := mem_gather.1 hq
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ho
    exact mem_gather.2 ⟨s, hs, pushX_mem h h1⟩
  · exact Or.inr hq

theorem all_of_all {f : Square → Bool} (h : Square.all.all f = true) (s : Square) : f s = true := List.all_eq_true.1 h s (Square.mem_all s)

theorem within_of {a b : UInt64} (h : ∀ q, mem a q = true → mem b q = true) : within a b = true := by
  rw [within, Bool.or_eq_true, beq_iff_eq, beq_iff_eq]
  right
  refine word_ext fun q => ?_
  simp only [mem_and, mem_not, mem_zero, Bool.and_eq_false_imp, Bool.not_eq_false']
  exact h q

/-- All rows of such a table are fine. -/
theorem fineBig_rows (h : Big m) {t : Tab} (f : S.fineBig m t = true) (hk : t.block k ≠ 255) (K X : Square) :
    rowW S.claims m K k X K = true ∧ rowB S.claims m K k X K = true := by
  have := all_of_all f k
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  have := all_of_all (all_of_all (this.resolve_left hk) K) X
  simp only [Bool.and_eq_true] at this
  obtain ⟨w, b⟩ := this
  have own : (S.nearby m).own = S.tabs[m]? := rfl
  have kings : (S.nearby m).kings[K] = S.kingsAt m K := by simp [nearby]
  have steps : (S.nearby m).steps[k] = S.stepsAt m k := by simp [nearby]
  have ways : (S.nearby m).ways[X] = rides m.x (m.V ||| m.O) X := by simp [nearby]
  have reach : (S.nearby m).reach[X] = reachOf (rides m.x (m.V ||| m.O) X) := by simp [nearby]
  have trips : (S.nearby m).trips[X] = S.trips m X := by simp [nearby]
  rw [own, ways, reach, kings, trips] at w
  rw [own, steps] at b
  rw [wordW_eq h] at w
  rw [wordB_eq h] at b
  constructor
  · unfold rowW
    show (S.qw m K k X K == 0 || _) = true
    rw [Bool.or_eq_true] at w ⊢
    refine w.imp id fun w => ?_
    rw [Bool.and_eq_true] at w ⊢
    exact ⟨within_of fun q hq => quietX_mem h (within_mem w.1 hq), within_of fun q hq => whiteX_mem h (within_mem w.2 hq)⟩
  · unfold rowB
    show (S.qb m K k X K == 0 || _) = true
    rw [Bool.or_eq_true] at b ⊢
    refine b.imp id fun b => ?_
    rw [Bool.and_eq_true] at b ⊢
    refine ⟨within_of fun q hq => ?_, ?_⟩
    · rcases Bool.or_eq_true _ _ ▸ b.1 with hit | b
      · unfold blackQ; rw [ite_eq_left hit]; exact mem_all q
      · exact blackX_mem h (within_mem b hq)
    · have b := b.2
      rw [Bool.or_eq_true] at b ⊢
      refine b.imp (fun b => ?_) fun b => ?_
      rotate_left
      · obtain ⟨e, he, b⟩ := List.any_eq_true.1 b
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 he
        dsimp only at b
        rw [wordB_eq (show Big (m.next v) from h)] at b
        exact List.any_eq_true.2 ⟨v, hv, b⟩
      rw [Bool.or_eq_true] at b ⊢
      refine b.imp id fun b => ?_
      rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨h.2, fun x hx => ?_⟩
      have := (mem_foldl_and b).2 (m.alone x, S.tabs[m.alone x]?) (List.mem_map.2 ⟨x, hx, rfl⟩)
      dsimp only at this
      rw [smallB_eq (n := m.alone x) (like_pawn h.1 hx) h.2 rfl] at this
      exact this

/-- All rows of a table, the quick way if there is one. -/
def swiftTab (S : Shelf) (m : Key) (t : Tab) : Bool := if m.z ≠ .pawn ∧ m.x ≠ .pawn ∧ m.y = .pawn then S.fineBig m t else S.fineTab m t

theorem swiftTab_fine {t : Tab} (h : S.swiftTab m t = true) : S.fineTab m t = true := by
  unfold swiftTab at h
  split at h
  · rename_i c
    unfold fineTab
    refine List.all_eq_true.2 fun k _ => ?_
    rw [Bool.or_eq_true, decide_eq_true_eq]
    by_cases hk : t.block k = 255
    · exact Or.inl hk
    · refine Or.inr (List.all_eq_true.2 fun K _ => ?_)
      rw [ite_eq_right c.1, ite_eq_right c.2.1]
      refine List.all_eq_true.2 fun X _ => ?_
      rw [Bool.and_eq_true]; exact fineBig_rows c.2 h hk K X
  · exact h

end Shelf

end Solve
