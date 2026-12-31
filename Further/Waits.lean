import Further.Pairs

/-!
# The quick check where Black waits

White has two knights, and Black has only pawns. `Shelf.fineWait` looks at each place of White's first knight on its own.
`Shelf.swiftWait` looks at all 64 places at the same time. What it accepts, `fineWait` accepts, too (`swiftWait_fine`).
-/

namespace Solve

open Scene

variable {S : Shelf} {n m : Key} {K k X Y s t : Square}

namespace Shelf

def waitB (S : Shelf) (n : Key) : ByteArray := match S.waits[n]? with | none => .empty | some d => d.b
def waitW (S : Shelf) (n : Key) : ByteArray := match S.waits[n]? with | none => .empty | some d => d.w

theorem waitB_eq : rd8 (S.waitB n) (code K k Y) = S.tb n K k Y := by
  unfold waitB tb; cases S.waits[n]? <;> simp [rd8_empty]
theorem waitW_eq : rd8 (S.waitW n) (code K k Y) = S.tw n K k Y := by
  unfold waitW tw; cases S.waits[n]? <;> simp [rd8_empty]

/-- Black is to move: which squares his pawns attack, and the table. -/
structure Turn where
  hits : UInt64
  b : ByteArray

def turn (S : Shelf) (n : Key) : Turn := ⟨hitsB n.O, S.waitB n⟩

/-- If a pawn of Black's attacks White's king, White can't have gone there. -/
@[inline] def Turn.word (r : Turn) (K k Y : Square) : UInt64 := if mem r.hits K then all else rd8 r.b (code K k Y)

theorem turn_T (h : mem ((S.turn n).word K k Y) X = true) : mem (S.claims.T n K k Y) X = true := by
  unfold Turn.word turn at h
  unfold Claims.T
  split at h
  · rename_i c; rw [ite_eq_left c]; exact h
  · rename_i c
    rw [ite_eq_right c, mem_or, Bool.or_eq_true]
    rw [waitB_eq] at h; exact Or.inr h

/-- A white pawn goes on: the squares that have to be empty, and the table after that. (`none`: White gets a third man, and that is too much.) -/
structure March where
  path : UInt64
  to : Option Turn

/-- All moves of the white pawn on `s`. -/
def goesW (S : Shelf) (m : Key) (s : Square) : List March :=
  (match s.step (0, 1) with
    | none => []
    | some t => if mem (m.V ||| m.O) t then [] else [⟨single t, if t.rank = 7 then none else some (S.turn (m.pawn s t))⟩]) ++
  (if s.rank = 1 then match s.step (0, 1), s.step (0, 2) with
    | some u, some t => if mem (m.V ||| m.O) u || mem (m.V ||| m.O) t then [] else [⟨single u ||| single t, some (S.turn (m.pawn s t))⟩]
    | _, _ => [] else []) ++
  (([((-1 : Int), (1 : Int)), (1, 1)].filterMap s.step).filter (mem m.O)).map fun t => ⟨0, if t.rank = 7 then none else some (S.turn (m.pawn s t))⟩

@[inline] def March.word (e : March) (K k Y : Square) : UInt64 := e.path ||| match e.to with | none => 0 | some r => r.word K k Y

/-- The table without the black pawn on `t`. (`l`: what has been looked up) -/
def struck (S : Shelf) (m : Key) (t : Square) : List (Square × Turn) → Turn
  | [] => S.turn (m.hit t)
  | (p, r) :: l => if p = t then r else struck S m t l

theorem struck_eq : ∀ {l : List (Square × Turn)}, (∀ e ∈ l, e.2 = S.turn (m.hit e.1)) → struck S m t l = S.turn (m.hit t)
  | [], _ => rfl
  | (p, r) :: l, h => by
    rw [struck]
    split
    · rename_i e; subst e; exact h (p, r) (by simp)
    · exact struck_eq fun e he => h e (List.mem_cons_of_mem _ he)

/-- White is to move, and `l` are the squares of his first knight where Black is said to hold. `kings`: where White's king can go. -/
@[inline] def waitsW (S : Shelf) (m : Key) (here : Turn) (kings pawns : List (Square × Turn)) (outs : List March) (K k Y : Square) (l : UInt64) : Bool :=
  let men := m.V ||| single K ||| single k ||| single Y
  (l &&& leap[k] == 0 && !mem leap[Y] k) &&
  kings.all (fun e => mem near[k] e.1 || decide (e.1 = Y) || l &&& ~~~(single e.1 ||| e.2.word e.1 k Y) == 0) &&
  l &&& hop ((gather (fun e => if mem (e.2.word K k Y) e.1 then 0 else single e.1) pawns ||| ~~~(m.O ||| here.word K k Y)) &&& ~~~men) == 0 &&
  jumpsOf[Y].all (fun e => mem (m.V ||| single K ||| single k) e.1 || l &&& ~~~(single e.1 ||| (if mem m.O e.1 then struck S m e.1 pawns else here).word K k e.1) == 0) &&
  outs.all fun e => e.path &&& men != 0 || l &&& ~~~e.word K k Y == 0

/-- All tables in which an answer at once is looked up. White has two knights, Black has only pawns and is to move. -/
structure Ready where
  one : Option Tab
  /-- A pawn takes a knight on that square; on the last rank (`crowns`) it becomes a queen or a knight. -/
  takes : List (Square × Option Tab)
  crowns : List (Square × Option Tab)
  /-- A pawn becomes a queen or a knight on that square, and White still has both. -/
  news : List (Square × Option Duo)

/-- Where the pawn on `s` can take. -/
@[inline] def aims (s : Square) : List Square := [((-1 : Int), (-1 : Int)), (1, -1)].filterMap s.step

def ready (S : Shelf) (n : Key) : Ready where
  one := S.tabs[(⟨.knight, .pawn, .pawn, n.V, n.O⟩ : Key)]?
  takes := (squares n.O).flatMap fun s => ((aims s).filter fun t => decide (t.rank ≠ 0)).map fun t => (t, S.tabs[(⟨.knight, .pawn, .pawn, n.V, less n.O s ||| single t⟩ : Key)]?)
  crowns := (squares n.O).flatMap fun s => ((aims s).filter fun t => decide (t.rank = 0)).flatMap fun t =>
    [.queen, .knight].map fun z => (t, S.tabs[(⟨.knight, .pawn, z, n.V, less n.O s⟩ : Key)]?)
  news := (squares n.O).flatMap fun s => match s.step (0, -1) with
    | none => []
    | some v => if v.rank = 0 then [.queen, .knight].map fun z => (v, S.duos[(⟨.knight, .knight, z, n.V, less n.O s⟩ : Key)]?) else []

/-- Black's man is new, on `v`. For which squares of the first knight does the table say that he holds? -/
def Ready.bits (d : Duo) (K k Y v : Square) : UInt64 := gather (fun X => if mem (pick d.w K k X Y) v then single X else 0) Square.all

/-- `answerA`, if all tables have been looked up. (`men`: where somebody stands, besides the first knight) -/
def Ready.word (r : Ready) (men : UInt64) (K k Y : Square) : UInt64 :=
  (if mem near[k] Y && !mem near[K] Y then Tab.aw r.one K Y else 0) |||
  gather (fun X => if !mem near[K] X && mem (Tab.aw r.one K X) Y then single X else 0) nbrs[k] |||
  gather (fun e => if mem (Tab.aw e.2 K k) Y then single e.1 else 0) r.takes |||
  gather (fun e => if mem (Tab.qw e.2 ⟨.knight, .pawn, .queen, 0, 0⟩ K k Y) e.1 then single e.1 else 0) r.crowns |||
  gather (fun e => if mem men e.1 then 0 else match e.2 with | none => 0 | some d => less (Ready.bits d K k Y e.1) e.1) r.news

theorem aw_knight {V O : UInt64} {t : Square} : S.aw ⟨.knight, .pawn, .pawn, V, O⟩ K t = Tab.aw S.tabs[(⟨.knight, .pawn, .pawn, V, O⟩ : Key)]? K t := by
  rw [aw]; simp [Key.bare]

theorem ready_new {V O : UInt64} {z : Kind} {t : Square} (h : mem (Tab.qw S.tabs[(⟨.knight, .pawn, z, V, O⟩ : Key)]? ⟨.knight, .pawn, .queen, 0, 0⟩ K k Y) t = true) :
    mem (S.new ⟨.knight, .pawn, z, V, O⟩ t K k) Y = true := by
  rw [new]
  simp only [Key.bare, reduceCtorEq, decide_false, Bool.false_and, ite_false, ne_eq, not_true_eq_false, Bool.false_eq_true]
  have h' : mem (Tab.qw S.tabs[(⟨.knight, .pawn, z, V, O⟩ : Key)]? ⟨.knight, .pawn, z, V, O⟩ K k Y) t = true := h
  refine mem_gather.2 ⟨Y, Square.mem_all Y, ?_⟩
  rw [ite_eq_left h']; simp

theorem crown_knight {V O : UInt64} {s t : Square} : crownA S.claims (Key.left ⟨.pawn, .pawn, .pawn, V, O⟩ .knight) K k s t =
    S.new ⟨.knight, .pawn, .queen, V, less O s⟩ t K k ||| S.new ⟨.knight, .pawn, .knight, V, less O s⟩ t K k := by
  simp only [crownA, Key.left, Key.fit, tie, cov, claims, reduceCtorEq, ite_false]

theorem ready_sub {n : Key} (h : mem ((S.ready n).word (n.V ||| n.O ||| single K ||| single k ||| single Y) K k Y) X = true) :
    mem (answerA S.claims ⟨.pawn, .pawn, .pawn, n.V, n.O⟩ K k Y .knight .knight) X = true := by
  unfold Ready.word at h
  rw [mem_or, mem_or, mem_or, mem_or, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
  unfold answerA
  rw [mem_or, mem_or, Bool.or_eq_true, Bool.or_eq_true]
  rcases h with (((h | h) | h) | h) | h
  · -- the king takes the second knight
    left; left
    split at h
    · rename_i c; rw [ite_eq_left c]; show mem (S.aw _ K Y) X = true; rw [show (Key.left ⟨.pawn, .pawn, .pawn, n.V, n.O⟩ .knight) = ⟨.knight, .pawn, .pawn, n.V, n.O⟩ from rfl, aw_knight]; exact h
    · simp at h
  · -- the first one
    left; right
    obtain ⟨t, ht, h⟩ := mem_gather.1 h
    refine mem_gather.2 ⟨t, ht, ?_⟩
    show mem (if (!mem near[K] t && mem (S.aw (Key.left ⟨.pawn, .pawn, .pawn, n.V, n.O⟩ .knight) K t) Y) = true then single t else 0) X = true
    rw [show (Key.left ⟨.pawn, .pawn, .pawn, n.V, n.O⟩ .knight) = ⟨.knight, .pawn, .pawn, n.V, n.O⟩ from rfl, aw_knight]; exact h
  · -- a pawn takes the first one
    right
    obtain ⟨e, he, h⟩ := mem_gather.1 h
    obtain ⟨s, hs, he⟩ := List.mem_flatMap.1 he
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
    obtain ⟨ht, r⟩ := List.mem_filter.1 ht
    refine mem_gather.2 ⟨s, hs, ?_⟩
    rw [mem_or, Bool.or_eq_true]; left
    refine mem_gather.2 ⟨t, ht, ?_⟩
    rw [decide_eq_true_eq] at r
    simp only [r, ite_false]
    show mem (if mem (S.aw ⟨.knight, .pawn, .pawn, n.V, less n.O s ||| single t⟩ K k) Y = true then single t else 0) X = true
    rw [aw_knight]; exact h
  · -- the same on the last rank
    right
    obtain ⟨e, he, h⟩ := mem_gather.1 h
    obtain ⟨s, hs, he⟩ := List.mem_flatMap.1 he
    obtain ⟨t, ht, he⟩ := List.mem_flatMap.1 he
    obtain ⟨ht, r⟩ := List.mem_filter.1 ht
    rw [decide_eq_true_eq] at r
    refine mem_gather.2 ⟨s, hs, ?_⟩
    rw [mem_or, Bool.or_eq_true]; left
    refine mem_gather.2 ⟨t, ht, ?_⟩
    simp only [r, ite_true]
    have go : ∀ z, z = Kind.queen ∨ z = Kind.knight → e = (t, S.tabs[(⟨.knight, .pawn, z, n.V, less n.O s⟩ : Key)]?) →
        mem (if mem (crownA S.claims (Key.left ⟨.pawn, .pawn, .pawn, n.V, n.O⟩ .knight) K k s t) Y = true then single t else 0) X = true := by
      intro z hz e'
      subst e'
      split at h
      · rename_i c
        have : mem (crownA S.claims (Key.left ⟨.pawn, .pawn, .pawn, n.V, n.O⟩ .knight) K k s t) Y = true := by
          rw [crown_knight, mem_or, Bool.or_eq_true]
          rcases hz with rfl | rfl
          · left; exact ready_new c
          · right; exact ready_new c
        rw [ite_eq_left this]; exact h
      · simp at h
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with he | he
    · exact go .queen (Or.inl rfl) he
    · exact go .knight (Or.inr rfl) he
  · -- a pawn becomes a queen
    right
    obtain ⟨e, he, h⟩ := mem_gather.1 h
    obtain ⟨s, hs, he⟩ := List.mem_flatMap.1 he
    refine mem_gather.2 ⟨s, hs, ?_⟩
    rw [mem_or, Bool.or_eq_true]; right
    cases st : s.step (0, -1) with
    | none => rw [st] at he; simp at he
    | some v =>
      simp only [st] at he ⊢
      split at he
      · rename_i r
        have go : ∀ z, z = Kind.queen ∨ z = Kind.knight → e = (v, S.duos[(⟨.knight, .knight, z, n.V, less n.O s⟩ : Key)]?) →
            mem (n.V ||| n.O ||| single K ||| single k ||| single Y) v = false ∧ X ≠ v ∧ mem (S.qw ⟨.knight, .knight, z, n.V, less n.O s⟩ K k X Y) v = true := by
          intro z hz e'
          subst e'
          simp only at h
          split at h
          · simp at h
          rename_i free
          refine ⟨by simpa using free, ?_⟩
          cases d : S.duos[(⟨.knight, .knight, z, n.V, less n.O s⟩ : Key)]? with
          | none => rw [d] at h; simp at h
          | some d' =>
            rw [d] at h
            simp only [mem_less, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
            obtain ⟨X', _, h'⟩ := mem_gather.1 h.1
            split at h'
            · rename_i c
              rw [mem_single, decide_eq_true_eq] at h'; subst h'
              refine ⟨fun e => h.2 e.symm, ?_⟩
              rw [qw]
              simp only [Key.bare, Key.neat, reduceCtorEq, decide_false, Bool.false_and, ite_false, ne_eq, not_false_eq_true, decide_true, Bool.true_or, Bool.true_and, Bool.true_eq_false, ite_true, Bool.false_eq_true, d]
              exact c
            · simp at h'
        have fin : (mem (n.V ||| n.O ||| single K ||| single k ||| single Y) v = false ∧ X ≠ v ∧ (mem (S.qw ⟨.knight, .knight, .queen, n.V, less n.O s⟩ K k X Y) v = true ∨ mem (S.qw ⟨.knight, .knight, .knight, n.V, less n.O s⟩ K k X Y) v = true)) := by
          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with he | he
          · obtain ⟨a, b, c⟩ := go .queen (Or.inl rfl) he; exact ⟨a, b, Or.inl c⟩
          · obtain ⟨a, b, c⟩ := go .knight (Or.inr rfl) he; exact ⟨a, b, Or.inr c⟩
        rw [ite_eq_left ⟨r, fin.1⟩]
        refine mem_gather.2 ⟨X, Square.mem_all X, ?_⟩
        split
        · simp
        · rename_i no; exact absurd fin.2 no
      · simp at he

/-- A black pawn on `s` moves, but doesn't get to the last rank: the squares that have to be empty, and the table after that. -/
def goesB (S : Shelf) (m : Key) (s : Square) : List (UInt64 × ByteArray) :=
  (match s.step (0, -1) with
    | none => []
    | some t => if mem (m.V ||| m.O) t || decide (t.rank = 0) then [] else (single t, S.waitW (m.push s t)) ::
      (if s.rank = 6 ∧ mem (hitsW m.V) t = false then match s.step (0, -2) with
        | none => []
        | some u => if mem (m.V ||| m.O) u then [] else [(single t ||| single u, S.waitW (m.push s u))]
      else [])) ++
  (([((-1 : Int), (-1 : Int)), (1, -1)].filterMap s.step).filter fun t => mem m.V t && decide (t.rank ≠ 0)).map fun t => (0, S.waitW ((m.lose t).push s t))

/-- Black is to move, and `l` are the squares of White's first knight where he is said to hold. `kings`: where his king can go; `r`: his answers at once -/
@[inline] def waitsB (m : Key) (r : Ready) (kings : List (Square × ByteArray)) (downs : List (UInt64 × ByteArray)) (K k Y : Square) (l : UInt64) : Bool :=
  let l := kings.foldl (fun l e => if decide (e.1 = Y) || mem near[K] e.1 then l else l &&& ~~~less (rd8 e.2 (code K e.1 Y)) e.1) l
  l == 0 || (
  let l := downs.foldl (fun l e => if e.1 &&& (single K ||| single k ||| single Y) == 0 then l &&& ~~~(rd8 e.2 (code K k Y) &&& ~~~e.1) else l) l
  l == 0 || l &&& ~~~r.word (m.V ||| m.O ||| single K ||| single k ||| single Y) K k Y == 0)

/-- All rows of a table where White has two knights and Black waits. -/
def swiftWait (S : Shelf) (m : Key) : Bool :=
  decide (m.x = .knight ∧ m.y = .knight) &&
  (let here := S.turn m
  let b := S.waitB m
  let w := S.waitW m
  let pawns := (squares m.O).map fun p => (p, S.turn (m.hit p))
  let outs := (squares m.V).flatMap (S.goesW m)
  let downs := (squares m.O).flatMap (S.goesB m)
  let quick := S.ready m
  upto (fun K =>
    let kings := (nbrs[K].filter fun t => !mem m.V t).map fun t => (t, S.turn (m.hit t))
    upto (fun k =>
      let calm := !mem (hitsW m.V) k
      let us := (nbrs[k].filter fun t => !(mem m.O t || decide (t = K))).map fun t => (t, S.waitW (m.lose t))
      upto (fun Y =>
        let l := rd8 w (code K k Y)
        let r := rd8 b (code K k Y)
        (l == 0 || (calm && S.waitsW m here kings pawns outs K k Y l)) && (r == 0 || waitsB m quick us downs K k Y r)) 64) 64) 64)

/-! ## It says no more than the slow check -/

theorem rides_knight {occ : UInt64} : rides .knight occ X = jumpsOf[X] := by rw [rides_quick]; rfl

theorem mem_jumps {e : Square × UInt64} : e ∈ jumpsOf[X] ↔ e.2 = 0 ∧ e.1 ∈ leaps.filterMap X.step := by
  simp only [jumpsOf, Fin.getElem_fin, Vector.getElem_ofFn]
  constructor
  · intro h; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h; exact ⟨rfl, ht⟩
  · rintro ⟨h1, h2⟩; exact List.mem_map.2 ⟨e.1, h2, by rw [← h1]⟩

theorem none_mem {a b : UInt64} (h : (a &&& b == 0) = true) (ha : mem a X = true) : mem b X = false := by
  have := congrArg (mem · X) (beq_iff_eq.1 h)
  simpa [mem_and, ha] using this

/-- What `goesW` says about one move of a pawn. -/
theorem March.fine {e : March} {l men : UInt64} (h : (e.path &&& men != 0 || l &&& ~~~e.word K k Y == 0) = true) (free : ∀ u, mem e.path u = true → mem men u = false) (hX : mem l X = true) :
    mem (e.word K k Y) X = true := by
  rw [Bool.or_eq_true, bne_iff_ne] at h
  refine clear_mem (h.resolve_left fun ne => ne (word_ext fun u => ?_)) hX
  rw [mem_and, mem_zero, Bool.and_eq_false_iff]
  cases hu : mem e.path u with
  | false => exact Or.inl rfl
  | true => exact Or.inr (free u hu)

theorem waitsW_fine (x : m.x = .knight) (y : m.y = .knight) {pawns kings : List (Square × Turn)} (hp : pawns = (squares m.O).map fun p => (p, S.turn (m.hit p)))
    (hk : kings = (nbrs[K].filter fun t => !mem m.V t).map fun t => (t, S.turn (m.hit t))) {l : UInt64} (calm : mem (hitsW m.V) k = false)
    (h : S.waitsW m (S.turn m) kings pawns ((squares m.V).flatMap (S.goesW m)) K k Y l = true) (hX : mem l X = true) :
    mem (quietQ m K k X Y) k = true ∧ whiteT S.claims m K k X Y = true := by
  have xn : m.x ≠ .pawn := by rw [x]; decide
  have yn : m.y ≠ .pawn := by rw [y]; decide
  simp only [waitsW, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have h1 := none_mem h1 hX
  have lookup : ∀ {t}, (if mem m.O t then struck S m t pawns else S.turn m) = S.turn (m.hit t) := by
    intro t
    split
    · exact struck_eq fun e he => by rw [hp] at he; obtain ⟨p, _, rfl⟩ := List.mem_map.1 he; rfl
    · rename_i no; rw [hit_same (by simpa using no)]
  refine ⟨?_, ?_⟩
  · -- nobody gives check
    unfold quietQ
    rw [ite_eq_right (by rw [calm]; decide), ite_eq_right xn, ite_eq_right yn, x, y, rides_knight, rides_knight, mem_and, Bool.and_eq_true]
    constructor
    · refine mem_every_of (mem_all k) fun e he => ?_
      obtain ⟨_, he⟩ := mem_jumps.1 he
      have : e.1 ≠ k := by rintro rfl; rw [mem_leap.2 (leap_symm he)] at h1; cases h1
      rw [ite_eq_right (by simp [this])]; exact mem_all k
    · refine mem_every_of (mem_all k) fun e he => ?_
      obtain ⟨_, he⟩ := mem_jumps.1 he
      have : e.1 ≠ k := by rintro rfl; rw [mem_leap.2 he] at h2; cases h2
      rw [ite_eq_right (by simp [this])]; exact mem_all k
  · simp only [whiteT, Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨⟨fun t ht => ?_, fun e he => ?_⟩, fun e he => ?_⟩, fun s hs => ?_⟩
    · -- the king
      simp only [mem_or, mem_single, Bool.or_eq_true, decide_eq_true_eq]
      by_cases v : mem m.V t = true
      · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl v)))))
      have := h3 (t, S.turn (m.hit t)) (by rw [hk]; exact List.mem_map.2 ⟨t, List.mem_filter.2 ⟨ht, by simpa using v⟩, rfl⟩)
      simp only [Bool.or_eq_true, decide_eq_true_eq] at this
      rcases this with (a | a) | a
      · exact Or.inl (Or.inl a)
      · exact Or.inl (Or.inr (Or.inr a.symm))
      · have := clear_mem a hX
        rw [mem_or, mem_single, Bool.or_eq_true, decide_eq_true_eq] at this
        rcases this with a | a
        · exact Or.inl (Or.inr (Or.inl (Or.inr a.symm)))
        · exact Or.inr (turn_T a)
    · -- the first knight
      rw [x, rides_knight] at he
      obtain ⟨_, he⟩ := mem_jumps.1 he
      cases c : mem (m.V ||| single K ||| single k ||| single Y) e.1 with
      | true => simp
      | false =>
        have a : mem (S.claims.T (m.hit e.1) K k Y) e.1 = true := by
          apply Classical.byContradiction; intro no
          have bad : mem ((gather (fun e => if mem (e.2.word K k Y) e.1 then 0 else single e.1) pawns ||| ~~~(m.O ||| (S.turn m).word K k Y)) &&&
              ~~~(m.V ||| single K ||| single k ||| single Y)) e.1 = true := by
            rw [mem_and, mem_not, c, mem_or, mem_not, mem_or]
            by_cases o : mem m.O e.1 = true
            · have : mem (gather (fun e => if mem (e.2.word K k Y) e.1 then 0 else single e.1) pawns) e.1 = true := by
                refine mem_gather.2 ⟨(e.1, S.turn (m.hit e.1)), by rw [hp]; exact List.mem_map.2 ⟨e.1, mem_squares.2 o, rfl⟩, ?_⟩
                rw [ite_eq_right fun a => no (turn_T a)]; simp
              rw [this]; simp
            · have o : mem m.O e.1 = false := by simpa using o
              rw [hit_same o] at no
              have : mem ((S.turn m).word K k Y) e.1 = false := by
                cases a : mem ((S.turn m).word K k Y) e.1 with
                | false => rfl
                | true => exact absurd (turn_T a) no
              rw [o, this]; simp
          have := none_mem h4 hX
          rw [hop_mem bad he] at this; cases this
        simp [a]
    · -- the second one
      rw [y, rides_knight] at he
      have he' := he
      obtain ⟨_, he⟩ := mem_jumps.1 he
      have := h5 e he'
      rw [lookup, Bool.or_eq_true] at this
      simp only [Bool.or_eq_true]
      rcases this with a | a
      · left; left; left; left
        rw [mem_or, a]; rfl
      · have := clear_mem a hX
        rw [mem_or, mem_single, Bool.or_eq_true, decide_eq_true_eq] at this
        rcases this with a | a
        · left; left; left; left; rw [mem_or, mem_single, a]; simp
        · exact Or.inr (turn_T a)
    · -- a pawn
      have hs' := mem_squares.1 hs
      have go : ∀ e ∈ S.goesW m s, (e.path &&& (m.V ||| single K ||| single k ||| single Y) != 0 || l &&& ~~~e.word K k Y == 0) = true := fun e he => h6 e (List.mem_flatMap.2 ⟨s, hs, he⟩)
      have full : ∀ u, mem (m.V ||| single K ||| single k ||| m.O ||| single X ||| single Y) u = (mem (m.V ||| m.O) u || mem (m.V ||| single K ||| single k ||| single Y) u || mem (single X) u) := fun u => by
        simp only [mem_or]; cases mem m.V u <;> cases mem m.O u <;> cases mem (single K) u <;> cases mem (single k) u <;> cases mem (single X) u <;> cases mem (single Y) u <;> rfl
      refine ⟨⟨?_, ?_⟩, fun t ht => ?_⟩
      · cases e : s.step (0, 1) with
        | none => rfl
        | some t =>
          show (mem _ t || _) = true
          rw [full]
          cases c : mem (m.V ||| m.O) t with
          | true => rfl
          | false =>
          cases c' : mem (m.V ||| single K ||| single k ||| single Y) t with
          | true => simp
          | false =>
          cases c'' : mem (single X) t with
          | true => simp
          | false =>
            have := March.fine (X := X) (go ⟨single t, if t.rank = 7 then none else some (S.turn (m.pawn s t))⟩ (by
              unfold goesW; rw [e]; simp only [List.mem_append]; left; left; rw [c]; simp)) (fun u hu => by
              simp only [mem_single, decide_eq_true_eq] at hu; subst hu; exact c') hX
            have nX : t ≠ X := by rintro rfl; simp at c''
            by_cases r : t.rank = 7
            · simp [March.word, r, nX] at this
            · simp only [March.word, r, ite_false, mem_or, mem_single, nX, decide_false, Bool.false_or] at this
              simp [r, turn_T this]
      · by_cases r1 : s.rank = 1
        · simp only [r1, ne_eq, not_true_eq_false, decide_false, Bool.false_or]
          cases e : s.step (0, 1) with
          | none => rfl
          | some u =>
            cases e' : s.step (0, 2) with
            | none => rfl
            | some t =>
              show (mem _ u || mem _ t || _) = true
              rw [full, full]
              cases c : mem (m.V ||| m.O) u with
              | true => rfl
              | false =>
              cases d : mem (m.V ||| m.O) t with
              | true => simp
              | false =>
              cases c' : mem (m.V ||| single K ||| single k ||| single Y) u with
              | true => simp
              | false =>
              cases d' : mem (m.V ||| single K ||| single k ||| single Y) t with
              | true => simp
              | false =>
              cases c'' : mem (single X) u with
              | true => simp
              | false =>
              cases d'' : mem (single X) t with
              | true => simp
              | false =>
                have := March.fine (X := X) (go ⟨single u ||| single t, some (S.turn (m.pawn s t))⟩ (by
                  unfold goesW; rw [e, e', ite_eq_left r1]; simp only [List.mem_append]; left; right; rw [c, d]; simp)) (fun v hv => by
                  simp only [mem_or, mem_single, Bool.or_eq_true, decide_eq_true_eq] at hv
                  rcases hv with rfl | rfl
                  · exact c'
                  · exact d') hX
                have nu : u ≠ X := by rintro rfl; simp at c''
                have nt : t ≠ X := by rintro rfl; simp at d''
                simp only [March.word, mem_or, mem_single, nu, nt, decide_false, Bool.false_or] at this
                simp [turn_T this]
        · simp [r1]
      · cases o : mem m.O t with
        | false => rfl
        | true =>
          have := March.fine (X := X) (go ⟨0, if t.rank = 7 then none else some (S.turn (m.pawn s t))⟩ (by
            unfold goesW; simp only [List.mem_append]; right
            exact List.mem_map.2 ⟨t, List.mem_filter.2 ⟨ht, o⟩, rfl⟩)) (fun u hu => by simp at hu) hX
          by_cases r : t.rank = 7
          · simp [March.word, r] at this
          · simp only [March.word, r, ite_false, mem_or, mem_zero, Bool.false_or] at this
            simp [r, turn_T this]

/-- What is left after each part of a list has taken something away. -/
theorem mem_foldl_drop {α : Type} {f : UInt64 → α → UInt64} {P : α → Prop} (step : ∀ (l : UInt64) (e : α), mem l X = true → mem (f l e) X = true ∨ P e) :
    ∀ {l : List α} {a : UInt64}, mem a X = true → mem (l.foldl f a) X = true ∨ ∃ e ∈ l, P e
  | [], _, h => Or.inl h
  | e :: l, a, h => by
    rw [List.foldl_cons]
    rcases step a e h with h | h
    · exact (mem_foldl_drop step h).imp id fun ⟨e', he, p⟩ => ⟨e', List.mem_cons_of_mem _ he, p⟩
    · exact Or.inr ⟨e, by simp, h⟩

theorem waitsB_fine (x : m.x = .knight) (y : m.y = .knight) {kings : List (Square × ByteArray)} (hk : kings = (nbrs[k].filter fun t => !(mem m.O t || decide (t = K))).map fun t => (t, S.waitW (m.lose t))) {l : UInt64}
    (h : waitsB m (S.ready m) kings ((squares m.O).flatMap (S.goesB m)) K k Y l = true) (hX : mem l X = true) :
    mem (answerA S.claims ⟨.pawn, .pawn, .pawn, m.V, m.O⟩ K k Y m.x m.y) X = true ∨ blackT S.claims m K k X Y = true := by
  unfold waitsB at h
  -- the king
  have a := mem_foldl_drop (X := X) (f := fun l (e : Square × ByteArray) => if decide (e.1 = Y) || mem near[K] e.1 then l else l &&& ~~~less (rd8 e.2 (code K e.1 Y)) e.1)
    (P := fun e => e.1 ≠ Y ∧ mem near[K] e.1 = false ∧ e.1 ≠ X ∧ mem (rd8 e.2 (code K e.1 Y)) X = true) (fun l e hl => by
      show mem (if decide (e.1 = Y) || mem near[K] e.1 then l else l &&& ~~~less (rd8 e.2 (code K e.1 Y)) e.1) X = true ∨ _
      split
      · exact Or.inl hl
      · rename_i no
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at no
        cases c : mem (less (rd8 e.2 (code K e.1 Y)) e.1) X with
        | false => left; rw [mem_and, mem_not, hl, c]; rfl
        | true =>
          right
          rw [mem_less, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at c
          exact ⟨no.1, no.2, c.2, c.1⟩) (l := kings) hX
  rcases a.symm with ⟨e, he, h1, h2, h3, h4⟩ | a
  · right
    rw [hk] at he
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
    obtain ⟨ht, no⟩ := List.mem_filter.1 ht
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at no
    simp only at h1 h2 h3 h4
    rw [waitW_eq] at h4
    simp only [blackT, Bool.or_eq_true, List.any_eq_true]
    refine Or.inl ⟨t, ht, ?_⟩
    simp only [mem_or, mem_single, no.1, h2, Ne.symm no.2, Ne.symm h1, Ne.symm h3, decide_false, Bool.or_false, Bool.not_false, Bool.true_and]
    exact h4
  simp only [ne_zero_of_mem a, Bool.false_or] at h
  -- a pawn
  have b := mem_foldl_drop (X := X) (f := fun l (e : UInt64 × ByteArray) => if e.1 &&& (single K ||| single k ||| single Y) == 0 then l &&& ~~~(rd8 e.2 (code K k Y) &&& ~~~e.1) else l)
    (P := fun e => (e.1 &&& (single K ||| single k ||| single Y) == 0) = true ∧ mem e.1 X = false ∧ mem (rd8 e.2 (code K k Y)) X = true) (fun l e hl => by
      show mem (if e.1 &&& (single K ||| single k ||| single Y) == 0 then l &&& ~~~(rd8 e.2 (code K k Y) &&& ~~~e.1) else l) X = true ∨ _
      split
      · rename_i z
        cases c : mem (rd8 e.2 (code K k Y) &&& ~~~e.1) X with
        | false => left; rw [mem_and, mem_not, hl, c]; rfl
        | true =>
          right
          rw [mem_and, mem_not, Bool.and_eq_true, Bool.not_eq_true'] at c
          exact ⟨z, c.2, c.1⟩
      · exact Or.inl hl) (l := (squares m.O).flatMap (S.goesB m)) a
  rcases b with b | ⟨e, he, h1, h2, h3⟩
  · rw [ne_zero_of_mem b, Bool.false_or] at h
    rw [x, y]; exact Or.inl (ready_sub (clear_mem h b))
  · right
    obtain ⟨s, hs, he⟩ := List.mem_flatMap.1 he
    simp only [blackT, Bool.or_eq_true, List.any_eq_true]
    refine Or.inr ⟨s, hs, ?_⟩
    have men : ∀ {u}, mem e.1 u = true → mem (m.V ||| m.O) u = false → mem (m.V ||| m.O ||| single K ||| single k ||| single X ||| single Y) u = false := by
      intro u hu o
      have a := none_mem h1 hu
      have b : mem (single X) u = false := by
        cases c : mem (single X) u with
        | false => rfl
        | true => rw [mem_single, decide_eq_true_eq] at c; subst c; rw [h2] at hu; cases hu
      simp only [mem_or, Bool.or_eq_false_iff] at a o ⊢
      simp only [b, o.1, o.2, a.1.1, a.1.2, a.2, and_self]
    simp only [pushT, Bool.or_eq_true, List.any_eq_true]
    unfold goesB at he
    rw [List.mem_append] at he
    rcases he with he | he
    · left
      cases st : s.step (0, -1) with
      | none => rw [st] at he; simp at he
      | some t =>
        simp only [st] at he ⊢
        split at he
        · simp at he
        rename_i no
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at no
        rcases List.mem_cons.1 he with rfl | he
        · have := men (u := t) (by simp) no.1
          simp only [waitW_eq] at h3
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, Bool.or_eq_true]
          exact ⟨⟨this, no.2⟩, Or.inl h3⟩
        · split at he
          · rename_i hh
            cases su : s.step (0, -2) with
            | none => rw [su] at he; simp at he
            | some u =>
              simp only [su] at he ⊢
              split at he
              · simp at he
              rename_i no'
              rw [List.mem_singleton] at he; subst he
              have m1 := men (u := t) (by simp) no.1
              have m2 := men (u := u) (by simp) (by simpa using no')
              simp only [waitW_eq] at h3
              simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, Bool.or_eq_true]
              exact ⟨⟨m1, no.2⟩, Or.inr ⟨⟨hh.1, hh.2⟩, m2, h3⟩⟩
          · simp at he
    · right
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
      obtain ⟨ht, no⟩ := List.mem_filter.1 ht
      rw [Bool.and_eq_true, decide_eq_true_eq] at no
      simp only [waitW_eq] at h3
      exact ⟨t, ht, by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨no, h3⟩⟩

/-- **What `swiftWait` accepts, `fineWait` accepts, too.** -/
theorem swiftWait_fine (h : S.swiftWait m = true) : S.fineWait m = true := by
  unfold swiftWait at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨x, y⟩, h⟩ := h
  simp only [fineWait, Bool.and_eq_true, List.all_eq_true]
  intro K _ k _ Y _
  have h := upto_true (upto_true (upto_true h K K.isLt) k k.isLt) Y Y.isLt
  simp only [Bool.and_eq_true, waitW_eq, waitB_eq] at h
  refine ⟨fun X hX => ?_, fun X hX => ?_⟩
  · have hX := mem_squares.1 hX
    have h := h.1
    rw [ne_zero_of_mem hX, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact waitsW_fine x y rfl rfl h.1 h.2 hX
  · have hX := mem_squares.1 hX
    have h := h.2
    rw [ne_zero_of_mem hX, Bool.false_or] at h
    rw [Bool.or_eq_true]
    exact waitsB_fine x y rfl h hX

end Shelf

end Solve
