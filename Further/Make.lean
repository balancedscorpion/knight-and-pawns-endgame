import Further.Waits

/-!
# Making the tables

A list says which tables are needed, and which squares of Black's king in each of them. Everything else is worked out here:
begin with everything claimed, and take away what fails, until nothing fails any more.

Nothing has to be proven about this file: `Further/Run.lean` checks every table that is made here.
-/

namespace Solve

namespace Make

open Scene

@[inline] def push8 (b : ByteArray) (x : UInt64) : ByteArray :=
  b.push x.toUInt8 |>.push (x >>> 8).toUInt8 |>.push (x >>> 16).toUInt8 |>.push (x >>> 24).toUInt8
    |>.push (x >>> 32).toUInt8 |>.push (x >>> 40).toUInt8 |>.push (x >>> 48).toUInt8 |>.push (x >>> 56).toUInt8

@[inline] def set8 (b : ByteArray) (i : Nat) (x : UInt64) : ByteArray :=
  let j := 8 * i
  b.set! j x.toUInt8 |>.set! (j + 1) (x >>> 8).toUInt8 |>.set! (j + 2) (x >>> 16).toUInt8 |>.set! (j + 3) (x >>> 24).toUInt8
    |>.set! (j + 4) (x >>> 32).toUInt8 |>.set! (j + 5) (x >>> 40).toUInt8 |>.set! (j + 6) (x >>> 48).toUInt8 |>.set! (j + 7) (x >>> 56).toUInt8

/-- What the other tables say. As long as White stays in this one, nothing is wrong. -/
def others (S : Shelf) (m : Key) : Claims :=
  { S.claims with
    ab := fun n K k => if n = m then all else S.ab n K k
    qb := fun n K k X Y => if n = m then all else S.qb n K k X Y }

/-- For which squares of White's man is Black stalemated? (`todo`: the ones that matter) -/
def stale (m : Key) (K k : Square) (todo : UInt64) : UInt64 :=
  if m.O &&& 0xFF000000 != 0 || hitsB m.O &&& m.V != 0 then 0 else
  let men := m.V ||| m.O ||| single K ||| single k
  let fronts := (m.O >>> 8) &&& ~~~men
  let runs := near[k] &&& ~~~near[K] &&& ~~~m.O &&& ~~~hitsW m.V
  if m.x = .pawn then (if fronts == 0 && runs == 0 && mem todo K && stuck m K k K then single K else 0) else
  let todo := if fronts == 0 then todo else if fronts &&& (fronts - 1) == 0 then todo &&& fronts else 0
  if todo == 0 then 0 else
  gather (fun X => if mem runs X || runs &&& ~~~goes m.x (m.V ||| m.O ||| single K) (single X) != 0 || !stuck m K k X then 0 else single X) (squares (todo &&& ~~~men))

/-- The blocks for these squares of Black's king. -/
def blocks (ks : List Square) : ByteArray := Id.run do
  let mut at_ := ByteArray.emptyWithCapacity 64
  let mut n : UInt8 := 0
  for s in Square.all do
    if ks.contains s then
      at_ := at_.push n
      n := n + 1
    else at_ := at_.push 255
  return at_

/-- Black has only pawns. -/
def workA (S : Shelf) (m : Key) (ks : List Square) : Tab := Id.run do
  let C := others S m
  let S0 := m.V ||| m.O
  let at_ := blocks ks
  let lone := m.x = .pawn
  let n := ks.length * 64
  let mut fixW := ByteArray.emptyWithCapacity (8 * n)
  let mut fixB := ByteArray.emptyWithCapacity (8 * n)
  let mut b := ByteArray.emptyWithCapacity (8 * n)
  let mut w := ByteArray.emptyWithCapacity (8 * n)
  for k in ks do
    for K in Square.all do
      if K = k || mem near[K] k || mem S0 K || mem S0 k then
        -- no place at all; but if White's king would be attacked by a pawn, all is well
        let h := if mem (hitsB m.O) K then all else 0
        fixW := push8 fixW 0; w := push8 w 0; fixB := push8 fixB h; b := push8 b h
      else
        let free := if lone then single K else ~~~(S0 ||| single K ||| single k)
        let l := free &&& quietA m K k
        let l := if l == 0 then 0 else l &&& whiteA C m K k
        fixW := push8 fixW l; w := push8 w l
        if mem (hitsB m.O) K then fixB := push8 fixB all; b := push8 b all
        else
          let h := blackA C m K k &&& free
          let h := h ||| stale m K k (free &&& ~~~h)
          fixB := push8 fixB h; b := push8 b free
  let mut again := true
  let mut dw := ByteArray.mk (Array.replicate n 1)
  let mut db := ByteArray.mk (Array.replicate n 1)
  while again do
    again := false
    for k in ks do
      let blk := (at_.get! k.val).toNat * 64
      for K in Square.all do
        let i := blk + K.val
        if dw.get! i = 0 then continue
        dw := dw.set! i 0
        let was := rd8 w i
        if was == 0 then continue
        let mut l := was
        for t in nbrs[K] do
          if mem near[k] t || mem S0 t then continue
          let v := rd8 b (blk + t.val)
          l := if lone then (if mem v t then l else 0) else l &&& (v ||| single t)
        if !lone && l != 0 then
          let men := S0 ||| single K ||| single k
          l := l &&& ~~~goes m.x men (~~~men &&& ~~~rd8 b i)
        if l != was then
          w := set8 w i l
          db := db.set! i 1
          for t in nbrs[k] do
            let j := (at_.get! t.val).toNat
            if j < 255 then db := db.set! (j * 64 + K.val) 1
    for k in ks do
      let blk := (at_.get! k.val).toNat * 64
      for K in Square.all do
        let i := blk + K.val
        if db.get! i = 0 then continue
        db := db.set! i 0
        let was := rd8 b i
        if was == 0 || mem (hitsB m.O) K then continue
        let mut h := rd8 fixB i
        for t in nbrs[k] do
          if mem S0 t || mem near[K] t || t = K then continue
          let j := (at_.get! t.val).toNat
          if j < 255 then
            let v := rd8 w (j * 64 + K.val)
            h := h ||| (if lone then v else less v t)
        let l := was &&& h
        if l != was then
          b := set8 b i l
          again := true
          dw := dw.set! i 1
          for t in nbrs[K] do dw := dw.set! (blk + t.val) 1
  return ⟨at_, b, w⟩

/-- He has a queen or a knight, White has nothing but pawns. -/
def workLone (S : Shelf) (m : Key) (ks : List Square) : Tab := Id.run do
  let C := others S m
  let S0 := m.V ||| m.O
  let at_ := blocks ks
  let n := ks.length * 64
  let mut b := ByteArray.emptyWithCapacity (8 * n)
  let mut w := ByteArray.emptyWithCapacity (8 * n)
  let mut fixB := ByteArray.emptyWithCapacity (8 * n)
  for k in ks do
    for K in Square.all do
      if K = k || mem near[K] k || mem S0 K || mem S0 k then
        let h := less (if mem (hitsB m.O) K then all else 0) k
        w := push8 w 0; fixB := push8 fixB h; b := push8 b h
      else
        let men := S0 ||| single K ||| single k
        let l := ~~~men &&& quietQ m K k K K
        w := push8 w (if l == 0 then 0 else l &&& whiteQ C m K k K K)
        let gone := if (decide (m.y = .pawn) && (like m.x).all fun x => mem (S.ab (m.alone x) K k) K) || heir C m K k K K then single k else 0
        if mem (hitsB m.O) K then fixB := push8 fixB (less all k ||| gone); b := push8 b (less all k ||| gone)
        else
          fixB := push8 fixB ((blackQ C m K k K K &&& ~~~men) ||| gone)
          b := push8 b (~~~men ||| gone)
  let mut again := true
  while again do
    again := false
    for k in ks do
      let blk := (at_.get! k.val).toNat * 64
      for K in Square.all do
        let i := blk + K.val
        let was := rd8 w i
        if was == 0 then continue
        let mut l := was
        for t in nbrs[K] do
          if mem near[k] t || mem S0 t then continue
          l := l &&& after (rd8 b (blk + t.val)) k t
        if l != was then w := set8 w i l
    for k in ks do
      let blk := (at_.get! k.val).toNat * 64
      for K in Square.all do
        let i := blk + K.val
        let was := rd8 b i
        if was == 0 || mem (hitsB m.O) K then continue
        let men := S0 ||| single K ||| single k
        let mut h := rd8 fixB i ||| leads m.z men (rd8 w i &&& ~~~men)
        for t in nbrs[k] do
          if mem S0 t || mem near[K] t || t = K then continue
          let j := (at_.get! t.val).toNat
          if j < 255 then h := h ||| less (less (rd8 w (j * 64 + K.val)) t) k
        let l := was &&& h
        if l != was then
          b := set8 b i l
          again := true
  return ⟨at_, b, w⟩

/-- For `low`. -/
def lows : ByteArray := (List.range 64).foldl (fun a i => a.set! ((((1 : UInt64) <<< i.toUInt64) * 0x03f79d71b4cb0a89) >>> 58).toNat i.toUInt8) (ByteArray.mk (Array.replicate 64 0))
/-- The number of the lowest bit. -/
@[inline] def low (c : UInt64) : Nat := (lows.get! (((c &&& (0 - c)) * 0x03f79d71b4cb0a89) >>> 58).toNat).toNat
@[inline] def bit (n : Nat) : UInt64 := 1 <<< n.toUInt64

partial def fill (n : Nat) (x : UInt64) (a : ByteArray) : ByteArray := if n = 0 then a else fill (n - 1) x (push8 a x)
/-- `n` words `x`. -/
def words (n : Nat) (x : UInt64) : ByteArray := fill n x (ByteArray.emptyWithCapacity (8 * n))

/-! ## Black has a man, and White has one, too

A word for each place of both kings and of White's man. Only words are looked at again that a change can matter to: `cb` and `cw` have a word for each place of the kings,
with the squares of White's man where something has changed. -/

/-- What belongs to one table. -/
structure Big where
  S : Shelf
  m : Key
  N : Shelf.Near
  /-- All pawns. -/
  P : UInt64
  /-- White's pawns attack these squares, or Black's pawns those. -/
  seen : UInt64
  hits : UInt64
  /-- Only the moves that lead to other tables. -/
  kingsW : Array (List Shelf.Go)
  tripsW : Array (List Shelf.Trip)
  kingsB : Array (List Shelf.Go)
  /-- Where White's man gets to on the board of this table, without the squares of pawns. -/
  ways : Array (List (Square × UInt64))
  /-- The squares of Black's king, and the number of the block for each of them. -/
  ks : Array Square
  at_ : ByteArray

@[inline] def Big.block (g : @& Big) (k : Square) : Nat := (g.at_.get! k.val).toNat
/-- Can both kings stand there? -/
@[inline] def Big.stands (g : @& Big) (K k : Square) : Bool := !(K = k || mem near[K] k || mem g.P K || mem g.P k)

/-- What the other tables say, for each square of White's man. -/
partial def Big.first (g : @& Big) (K k : Square) (gone : UInt64) (X : Nat) (b w fix : ByteArray) : ByteArray × ByteArray × ByteArray :=
  if X ≥ 64 then (b, w, fix) else
  let Xs := square X
  let men := g.P ||| single K ||| single k ||| single Xs
  if mem (g.P ||| single K ||| single k) Xs then g.first K k gone (X + 1) (push8 b 0) (push8 w 0) (push8 fix 0) else
  let l := ~~~men &&& Shelf.quietX (mem g.seen k) g.N.ways[Xs] g.N.reach[Xs] K k
  let l := if l == 0 then 0 else l &&& Shelf.whiteX g.S g.m none g.kingsW[K.val]! g.tripsW[X]! g.N.outs g.N.last K k Xs
  let gone' := if mem gone Xs || g.N.next.any (fun e => mem (Shelf.wordB e.2.1 e.2.2 K k Xs) e.1) then single k else 0
  if mem g.hits K then let h := less all k ||| gone'; g.first K k gone (X + 1) (push8 b h) (push8 w l) (push8 fix h)
  else
    let h := Shelf.blackX g.m none g.kingsB[k.val]! g.N.bare g.N.takes g.N.pushes K k Xs (less (~~~men) k)
    g.first K k gone (X + 1) (push8 b (~~~men ||| gone')) (push8 w l) (push8 fix ((h &&& ~~~men) ||| gone'))

partial def none64 (h : UInt64) (n : Nat) (b w fix : ByteArray) : ByteArray × ByteArray × ByteArray :=
  if n = 0 then (b, w, fix) else none64 h (n - 1) (push8 b h) (push8 w 0) (push8 fix h)

partial def Big.start (g : @& Big) (r : Nat) (b w fix : ByteArray) : ByteArray × ByteArray × ByteArray :=
  if r ≥ g.ks.size * 64 then (b, w, fix) else
  let k := g.ks[r / 64]!
  let K := square r
  if !g.stands K k then (match none64 (if mem g.hits K then less all k else 0) 64 b w fix with | (b, w, fix) => g.start (r + 1) b w fix) else
  let gone := g.N.gone.foldl (fun a e => a &&& Shelf.smallB e.1 e.2 K k) all
  match g.first K k gone 0 b w fix with | (b, w, fix) => g.start (r + 1) b w fix

/-- White's king goes to `t`, and `j` is the place of the words after that. The words for his man in `c` may have changed. -/
partial def cutKing' (b : @& ByteArray) (i j : Nat) (k t : Square) (w : ByteArray) (c ch : UInt64) : ByteArray × UInt64 :=
  if c == 0 then (w, ch) else
  let X := low c
  let l := rd8 w (i + X)
  let n := l &&& after (rd8 b (j + X)) k t
  if n == l then cutKing' b i j k t w (c &&& (c - 1)) ch else cutKing' b i j k t (set8 w (i + X) n) (c &&& (c - 1)) (ch ||| bit X)

/-- White's man goes from one of the squares in `c` to one where something has changed (`new`). -/
partial def Big.cutMan (g : @& Big) (b : @& ByteArray) (i : Nat) (k : Square) (stop new : UInt64) (w : ByteArray) (c ch : UInt64) : ByteArray × UInt64 :=
  if c == 0 then (w, ch) else
  let X := low c
  let l := rd8 w (i + X)
  if l == 0 then g.cutMan b i k stop new w (c &&& (c - 1)) ch else
  let n := g.ways[X]!.foldl (fun l e => if (single e.1 ||| e.2) &&& stop != 0 || !mem new e.1 then l else l &&& (e.2 ||| after (rd8 b (i + e.1.val)) k e.1)) l
  if n == l then g.cutMan b i k stop new w (c &&& (c - 1)) ch else g.cutMan b i k stop new (set8 w (i + X) n) (c &&& (c - 1)) (ch ||| bit X)

def Big.kingsTo (g : @& Big) (b cb : @& ByteArray) (r blk : Nat) (k : Square) : List Square → ByteArray → UInt64 → ByteArray × UInt64
  | [], w, ch => (w, ch)
  | t :: l, w, ch =>
    if mem near[k] t || mem g.P t then g.kingsTo b cb r blk k l w ch else
    match cutKing' b (r * 64) ((blk + t.val) * 64) k t w (rd8 cb (blk + t.val) &&& ~~~single t) ch with
    | (w, ch) => g.kingsTo b cb r blk k l w ch

/-- White is to move. `cw` gets what has changed. -/
partial def Big.white (g : @& Big) (b cb : @& ByteArray) (r : Nat) (w cw : ByteArray) : ByteArray × ByteArray :=
  if r ≥ g.ks.size * 64 then (w, cw) else
  let k := g.ks[r / 64]!
  let K := square r
  if !g.stands K k then g.white b cb (r + 1) w (push8 cw 0) else
  match g.kingsTo b cb r (r / 64 * 64) k nbrs[K] w 0 with
  | (w, ch) =>
    let kings := single K ||| single k
    let new := rd8 cb r &&& ~~~(kings ||| g.P)
    if new == 0 then g.white b cb (r + 1) w (push8 cw ch) else
    match g.cutMan b (r * 64) k kings new w (goes g.m.x (g.P ||| kings) new &&& ~~~(kings ||| g.P)) ch with
    | (w, ch) => g.white b cb (r + 1) w (push8 cw ch)

/-- The words for White's man in `c`: does Black still have an answer? `tos`: his king's squares, with the place of their words -/
partial def Big.answers (g : @& Big) (w fix : @& ByteArray) (i : Nat) (K k : Square) (tos : @& List (Square × Nat)) (b : ByteArray) (c ch : UInt64) : ByteArray × UInt64 :=
  if c == 0 then (b, ch) else
  let X := low c
  let was := rd8 b (i + X)
  if was == 0 then g.answers w fix i K k tos b (c &&& (c - 1)) ch else
  let men := g.P ||| single K ||| single k ||| bit X
  let h := rd8 fix (i + X)
  let h := if was &&& ~~~h == 0 then h else h ||| leads g.m.z men (rd8 w (i + X) &&& ~~~men)
  let h := if was &&& ~~~h == 0 then h else tos.foldl (fun h t => if t.1.val = X then h else h ||| less (less (rd8 w (t.2 + X)) t.1) k) h
  let n := was &&& h
  if n == was then g.answers w fix i K k tos b (c &&& (c - 1)) ch else g.answers w fix i K k tos (set8 b (i + X) n) (c &&& (c - 1)) (ch ||| bit X)

/-- Black is to move. `cb` gets what has changed. -/
partial def Big.black (g : @& Big) (w cw fix : @& ByteArray) (r : Nat) (b cb : ByteArray) (some : Bool) : ByteArray × ByteArray × Bool :=
  if r ≥ g.ks.size * 64 then (b, cb, some) else
  let k := g.ks[r / 64]!
  let K := square r
  if !g.stands K k || mem g.hits K then g.black w cw fix (r + 1) b (push8 cb 0) some else
  let tos := nbrs[k].filterMap fun t => if mem near[K] t || mem g.P t || t = K || g.block t = 255 then none else Option.some (t, (g.block t * 64 + K.val) * 64)
  let todo := tos.foldl (fun a t => a ||| rd8 cw (t.2 / 64)) (rd8 cw r) &&& ~~~(g.P ||| single K ||| single k)
  if todo == 0 then g.black w cw fix (r + 1) b (push8 cb 0) some else
  match g.answers w fix (r * 64) K k tos b todo 0 with
  | (b, ch) => g.black w cw fix (r + 1) b (push8 cb ch) (some || ch != 0)

/-- Until nothing changes any more. In the first round (`new`) every word is looked at. -/
partial def Big.settle (g : @& Big) (fix : @& ByteArray) (b w cb : ByteArray) (new : Bool) : ByteArray × ByteArray :=
  let n := g.ks.size * 64
  match g.white b cb 0 w (ByteArray.emptyWithCapacity (8 * n)) with
  | (w, cw) => match g.black w (if new then words n all else cw) fix 0 b (ByteArray.emptyWithCapacity (8 * n)) false with
    | (b, cb, more) => if more then g.settle fix b w cb false else (b, w)

/-- He has a queen or a knight, White has a man, too. -/
def workBig (S : Shelf) (m : Key) (ks : List Square) : Tab :=
  let N := S.nearby m
  let P := m.V ||| m.O
  let g : Big := {
    S, m, N, P, seen := hitsW m.V, hits := hitsB m.O
    kingsW := N.kings.toArray.map fun l => l.filter fun e => mem m.O e.to
    tripsW := N.trips.toArray.map fun l => l.filter fun e => e.hit.isSome
    kingsB := N.steps.toArray.map fun l => l.filter fun e => mem m.V e.to
    ways := N.ways.toArray.map fun l => l.filter fun e => !mem P e.1
    ks := ks.toArray, at_ := blocks ks }
  let n := ks.length * 4096
  match g.start 0 (ByteArray.emptyWithCapacity (8 * n)) (ByteArray.emptyWithCapacity (8 * n)) (ByteArray.emptyWithCapacity (8 * n)) with
  | (b, w, fix) => match g.settle fix b w (words (ks.length * 64) all) true with
    | (b, w) => ⟨g.at_, b, w⟩

/-- One table. -/
def work (S : Shelf) (m : Key) (ks : List Square) : Tab :=
  if m.z = .pawn then workA S m ks else if m.x = .pawn then workLone S m ks else workBig S m ks

def kinds : Array Kind := #[.pawn, .knight, .bishop, .rook, .queen]

/-! ## White has two men

A knight on `X`, and a second man on `Y` that he has made; Black has a man, and both may have pawns. These tables are big:
a word for each place of both kings and of both men. So only words are looked at again that a change can matter to: `cb` and `cw` have a word for each place of
Black's king and the knight, with the squares of the second man where something has changed. Only the moves of White's king lead from one block to another;
everything else in a block is done at once, as often as something changes. -/

/-- The squares between two squares on a line. -/
def betweens : ByteArray := Id.run do
  let mut a := ByteArray.mk (Array.replicate (8 * 4096) 0)
  for s in Square.all do
    for e in rides .queen 0 s do a := set8 a (s.val * 64 + e.1.val) e.2
  return a

/-- What belongs to one square of White's king. -/
structure Place where
  K : Square
  /-- All pawns. -/
  S : UInt64
  V : UInt64
  /-- What White's pawns attack, and on which of these squares Black's man would be taken. -/
  seen : UInt64
  bad : UInt64
  /-- The second man is a knight. -/
  knight : Bool
  z : Kind
  /-- Black's pawn attacks White's king. -/
  hit : Bool
  /-- Where Black's king gets to from each square. -/
  kings : Array (List Square)
  /-- White has only the first man left, or only the second one; for each square of Black's king. -/
  aX : Array Row
  aY : Array Row
  /-- Black's pawn has taken a man on that square. -/
  hits : List (Square × Array Row × Array Row)
  /-- It goes on, or it takes a white pawn: the squares that have to be empty, and what holds then. -/
  moves : List (UInt64 × ByteArray)
  /-- White has lost the pawn on that square. -/
  fewer : List (Square × ByteArray)
  /-- Black's queens on the first rank: the squares between them and White's king, and the words where such a queen is Black's man. -/
  stay : List UInt64
  next : List (Square × ByteArray)
  deriving Inhabited

/-- Can both kings stand there, and White's knight? -/
@[inline] def Place.stands (p : Place) (k X : Square) : Bool := !(p.K = k || mem near[p.K] k || mem p.S p.K || mem p.S k || X = p.K || X = k || mem p.S X)

/-- Everything is claimed at first, if Black isn't in check with White to move. -/
partial def Place.start (p : Place) (r Y : Nat) (seen calm : UInt64) (b w : ByteArray) : ByteArray × ByteArray :=
  if r ≥ 4096 then (b, w) else
  let k := square (r / 64)
  let X := square r
  if Y ≥ 64 then
    let r := r + 1
    let k := square (r / 64)
    let X := square r
    p.start r 0 (if p.knight then leap[k] else rays (p.S ||| single p.K ||| single X) k) (if mem leap[X] k || mem p.seen k then 0 else ~~~p.bad) b w
  else if !p.stands k X || bit Y &&& (p.S ||| single p.K ||| single k ||| single X) != 0 then p.start r (Y + 1) seen calm (push8 b 0) (push8 w 0)
  else
    let free := ~~~(p.S ||| single p.K ||| single k ||| single X ||| bit Y)
    let quiet := if bit Y &&& seen == 0 then calm else if p.knight then 0 else calm &&& rd8 betweens (Y * 64 + k.val)
    let gone := if p.next.any (fun e => mem (rd8 e.2 (r * 64 + Y)) e.1) then single k else 0
    p.start r (Y + 1) seen calm (push8 b ((if p.hit then ~~~single k else free) ||| gone)) (push8 w (quiet &&& free))

/-- The words `w[i + Y]` for the squares `Y` in `c` lose what isn't in `g[j + Y]`, after White has gone to `t`. `ch`: which ones have changed -/
partial def cut (g : @& ByteArray) (j : Nat) (k t : Square) (i : Nat) (w : ByteArray) (c ch : UInt64) : ByteArray × UInt64 :=
  if c == 0 then (w, ch) else
  let Y := low c
  let l := rd8 w (i + Y)
  let n := l &&& after (rd8 g (j + Y)) k t
  if n == l then cut g j k t i w (c &&& (c - 1)) ch else cut g j k t i (set8 w (i + Y) n) (c &&& (c - 1)) (ch ||| bit Y)

/-- White's second man goes to `t` from the squares in `a`, and `g` is what holds then. -/
partial def cutTo (btw : @& ByteArray) (knight : Bool) (g : UInt64) (t i : Nat) (w : ByteArray) (a ch : UInt64) : ByteArray × UInt64 :=
  if a == 0 then (w, ch) else
  let Y := low a
  let l := rd8 w (i + Y)
  let n := l &&& (if knight then g else g ||| rd8 btw (Y * 64 + t))
  if n == l then cutTo btw knight g t i w (a &&& (a - 1)) ch else cutTo btw knight g t i (set8 w (i + Y) n) (a &&& (a - 1)) (ch ||| bit Y)

/-- White's second man goes to one of the squares in `c`. `stop`: where somebody stands besides Black's man -/
partial def cutLines (btw b : @& ByteArray) (knight : Bool) (stop : UInt64) (k : Square) (i : Nat) (w : ByteArray) (c ch : UInt64) : ByteArray × UInt64 :=
  if c == 0 then (w, ch) else
  let t := low c
  let a := (if knight then leap[square t] else rays stop (square t)) &&& ~~~stop
  match cutTo btw knight (after (rd8 b (i + t)) k (square t)) t i w a ch with
  | (w, ch) => cutLines btw b knight stop k i w (c &&& (c - 1)) ch

/-- White's knight goes to one of the squares in `c`. -/
partial def cutJumps (b cb : @& ByteArray) (k : Square) (i : Nat) (w : ByteArray) (c ch : UInt64) : ByteArray × UInt64 :=
  if c == 0 then (w, ch) else
  let t := low c
  match cut b ((k.val * 64 + t) * 64) k (square t) i w (rd8 cb (k.val * 64 + t) &&& ~~~bit t) ch with
  | (w, ch) => cutJumps b cb k i w (c &&& (c - 1)) ch

/-- White is to move: his two men. `cw` gets what has changed. -/
partial def Place.white (p : Place) (btw b cb : @& ByteArray) (r : Nat) (w cw : ByteArray) : ByteArray × ByteArray :=
  if r ≥ 4096 then (w, cw) else
  let k := square (r / 64)
  let X := square r
  if !p.stands k X then p.white btw b cb (r + 1) w (push8 cw 0) else
  let i := r * 64
  let kings := single p.K ||| single k
  match cutJumps b cb k i w (leap[X] &&& ~~~(kings ||| p.S)) 0 with
  | (w, ch) => match cutLines btw b p.knight (kings ||| single X ||| p.S) k i w (rd8 cb r &&& ~~~(kings ||| single X ||| p.S)) ch with
    | (w, ch) => p.white btw b cb (r + 1) w (push8 cw ch)

/-- White's king goes to a square in the list, with its block and what has changed there. -/
def cutKing (r i : Nat) (k X : Square) : List (Square × ByteArray × ByteArray) → ByteArray → UInt64 → ByteArray × UInt64
  | [], w, ch => (w, ch)
  | (t, b, cb) :: l, w, ch =>
    if mem near[k] t || t = X then cutKing r i k X l w ch else
    match cut b i k t i w (rd8 cb r &&& ~~~single t) ch with
    | (w, ch) => cutKing r i k X l w ch

partial def Place.whiteKing (p : Place) (to : @& List (Square × ByteArray × ByteArray)) (r : Nat) (w cw : ByteArray) : ByteArray × ByteArray :=
  if r ≥ 4096 then (w, cw) else
  let k := square (r / 64)
  let X := square r
  if !p.stands k X then p.whiteKing to (r + 1) w (push8 cw 0) else
  match cutKing r (r * 64) k X to w 0 with
  | (w, ch) => p.whiteKing to (r + 1) w (push8 cw ch)

/-- The words after Black's king has gone to `t`: he may have taken a pawn there. -/
def Place.after (p : Place) (w : ByteArray) (t : Square) : ByteArray :=
  if mem p.V t then (match p.fewer.find? fun e => e.1 = t with | some e => e.2 | none => .empty) else w

/-- Black is to move. On which squares in `was` does his man have an answer? -/
def Place.answer (p : Place) (w : @& ByteArray) (us : @& List Square) (k X Y : Square) (r : Nat) (was : UInt64) : UInt64 :=
  let men := p.S ||| single p.K ||| single k ||| single X ||| single Y
  let h := was &&& leads p.z men (rd8 w (r * 64 + Y.val) &&& ~~~men)
  if h == was then was else
  let h := h ||| sees p.z men p.K ||| gather (fun a => if a &&& men == 0 then ~~~a else 0) p.stay ||| single k
  if was &&& ~~~h == 0 then was else
  let h := us.foldl (fun h t => h ||| less (if t = X then p.aY[t.val]!.get Y else if t = Y then p.aX[t.val]!.get X else rd8 (p.after w t) ((t.val * 64 + X.val) * 64 + Y.val)) t) h
  if was &&& ~~~h == 0 then was else
  let h := if mem (p.aX[k.val]!.get X) Y then h ||| sees p.z men Y else h
  let h := if mem (p.aY[k.val]!.get Y) X then h ||| sees p.z men X else h
  let h := p.fewer.foldl (fun h e => if mem (rd8 e.2 (r * 64 + Y.val)) e.1 then h ||| sees p.z men e.1 else h) h
  let h := p.moves.foldl (fun h e => if e.1 &&& men != 0 then h else h ||| (rd8 e.2 (r * 64 + Y.val) &&& ~~~e.1)) h
  let h := p.hits.foldl (fun h e => if e.1 = X then h ||| e.2.2[k.val]!.get Y else if e.1 = Y then h ||| e.2.1[k.val]!.get X else h) h
  was &&& h

partial def Place.answers (p : Place) (w : @& ByteArray) (us : @& List Square) (k X : Square) (r : Nat) (b : ByteArray) (todo ch : UInt64) : ByteArray × UInt64 :=
  if todo == 0 then (b, ch) else
  let Y := square (low todo)
  let was := rd8 b (r * 64 + Y.val)
  let l := if was == 0 then 0 else p.answer w us k X Y r was
  if l == was then p.answers w us k X r b (todo &&& (todo - 1)) ch else p.answers w us k X r (set8 b (r * 64 + Y.val) l) (todo &&& (todo - 1)) (ch ||| single Y)

/-- Black is to move. `cb` gets what has changed, `all` what has changed there since the beginning of the round. -/
partial def Place.black (p : Place) (w cw : @& ByteArray) (r : Nat) (b cb sum : ByteArray) (some : Bool) : ByteArray × ByteArray × ByteArray × Bool :=
  if r ≥ 4096 then (b, cb, sum, some) else
  let k := square (r / 64)
  let X := square r
  if !p.stands k X then p.black w cw (r + 1) b (push8 cb 0) sum some else
  let us := p.kings[k.val]!
  let todo := us.foldl (fun a t => a ||| rd8 cw (t.val * 64 + X.val)) (rd8 cw r) &&& ~~~(p.S ||| single p.K ||| single k ||| single X)
  if todo == 0 then p.black w cw (r + 1) b (push8 cb 0) sum some else
  match p.answers w us k X r b todo 0 with
  | (b, ch) => if ch == 0 then p.black w cw (r + 1) b (push8 cb 0) sum some else p.black w cw (r + 1) b (push8 cb ch) (set8 sum r (rd8 sum r ||| ch)) true

/-- What is known about one square of White's king: the words, and what has changed in `b` in the last round. -/
structure Block where
  b : ByteArray
  w : ByteArray
  news : ByteArray
  more : Bool
  deriving Inhabited

/-- Everything but the moves of White's king, until nothing changes any more. -/
partial def Place.settle (p : Place) (btw b w cw sum : ByteArray) (some : Bool) : Block :=
  match p.black w cw 0 b (ByteArray.emptyWithCapacity 32768) sum false with
  | (b, cb, sum, more) => if !more then ⟨b, w, sum, some⟩ else
    match p.white btw b cb 0 w (ByteArray.emptyWithCapacity 32768) with
    | (w, cw) => p.settle btw b w cw sum true

/-- White takes the pawn on `t`. -/
def Place.takes (p : Place) (S : Shelf) (m : Key) (w : ByteArray) (t : Square) : ByteArray :=
  let n := m.hit t
  let there := S.sideB n p.K
  let king := S.sideB n t
  (List.range 4096).foldl (fun w r =>
    let k := square (r / 64)
    let X := square r
    if !p.stands k X then w else
    let i := r * 64
    let stop := single p.K ||| single k ||| single X
    let w := if mem near[p.K] t && !mem near[k] t then
        (List.range 64).foldl (fun w Y => let l := rd8 w (i + Y); if l == 0 then w else set8 w (i + Y) (l &&& Solve.after (Shelf.wordD n t k X (square Y) king r) k t)) w else w
    let w := if mem leap[X] t then
        (List.range 64).foldl (fun w Y => let l := rd8 w (i + Y); if l == 0 then w else set8 w (i + Y) (l &&& Solve.after (Shelf.wordD n p.K k t (square Y) there (k.val * 64 + t.val)) k t)) w else w
    let from_ := (if p.knight then leap[t] else rays (stop ||| less p.S t) t) &&& ~~~(stop ||| p.S)
    if from_ == 0 then w else
    (cutTo betweens p.knight (Solve.after (Shelf.wordD n p.K k X t there r) k t) t.val i w from_ 0).1) w

/-- A white pawn moves. -/
def Place.goes (p : Place) (w : ByteArray) (e : Shelf.Step) : ByteArray :=
  (List.range 4096).foldl (fun w r =>
    let k := square (r / 64)
    let X := square r
    if !p.stands k X || (single p.K ||| single k ||| single X) &&& e.path != 0 then w else
    (List.range 64).foldl (fun w Y =>
      let l := rd8 w (r * 64 + Y)
      if l == 0 || bit Y &&& e.path != 0 then w else
      set8 w (r * 64 + Y) (l &&& (e.path ||| match e.to with | none => 0 | some (n, a) => Shelf.wordD n p.K k X (square Y) a r))) w) w

/-- The table for `m`. (White's first man has to be a knight; otherwise it's empty.) -/
partial def duo (S : Shelf) (m : Key) : Duo :=
  if m.x ≠ .knight || m.y = .pawn || m.z = .pawn then ⟨#[], #[]⟩ else
  let S0 := m.V ||| m.O
  let whole (f : Duo → Array ByteArray) (n : Key) : Option (Array ByteArray) := (S.duos[n]?).bind fun d => let a := f d; if a.size = 64 && a.all isWhole then some a else none
  let down (s : Square) : List Square := [((-1 : Int), (-1 : Int)), (1, -1)].filterMap s.step
  let moves : List (UInt64 × Array ByteArray) := (squares m.O).flatMap fun s =>
    (match s.step (0, -1) with
      | none => []
      | some t => if mem S0 t then [] else
        ((whole Duo.w (m.push s t)).toList.map fun d => (single t, d)) ++
        (if s.rank ≠ 6 || mem (hitsW m.V) t then [] else match s.step (0, -2) with
          | none => []
          | some u => if mem S0 u then [] else (whole Duo.w (m.push s u)).toList.map fun d => (single t ||| single u, d))) ++
    ((down s).filter (mem m.V)).flatMap fun t => (whole Duo.w ((m.lose t).push s t)).toList.map fun d => (0, d)
  let fewer : List (Square × Array ByteArray) := (squares m.V).flatMap fun t => (whole Duo.w (m.lose t)).toList.map fun d => (t, d)
  let next : List (Square × Array ByteArray) := (squares m.stay).flatMap fun v => (whole Duo.b (m.next v)).toList.map fun d => (v, d)
  let place (S : Shelf) (m : Key) (K : Square) : Place :=
    { K := K, S := S0, V := m.V, seen := hitsW m.V, bad := hitsW m.V &&& ~~~m.O, knight := m.y = .knight, z := m.z, hit := mem (hitsB m.O) K
      kings := Square.all.toArray.map fun k => nbrs[k].filter fun t => !(mem near[K] t || mem m.O t || t = K)
      aX := Square.all.toArray.map fun k => S.rowsW (m.left m.x) K k
      aY := Square.all.toArray.map fun k => S.rowsW (m.left m.y) K k
      stay := Shelf.between m K
      next := next.map fun e => (e.1, e.2[K.val]!)
      hits := (squares m.O).flatMap fun p => ((down p).filter fun t => !mem S0 t && (t.rank ≠ 0 || S.tabs.contains ((m.left m.x).push p t) || S.tabs.contains ((m.left m.y).push p t))).map fun t =>
        (t, Square.all.toArray.map (fun k => S.rowsW ((m.left m.x).push p t) K k), Square.all.toArray.map fun k => S.rowsW ((m.left m.y).push p t) K k)
      moves := moves.map fun e => (e.1, e.2[K.val]!)
      fewer := fewer.map fun e => (e.1, e.2[K.val]!) }
  let first := (Square.all.map fun K => Task.spawn fun _ =>
    let p := place S.fresh m.fresh K
    match p.start 0 0 0 0 (ByteArray.emptyWithCapacity 2097152) (ByteArray.emptyWithCapacity 2097152) with
    | (b, w) => (p, b, w)).map (·.get)
  let blocks := first.toArray
  let rec go (l : Array (Place × Block)) (round : Nat) : Array (Place × Block) :=
    let r := ((List.range 64).map fun K => Task.spawn fun _ =>
      let S := S.fresh
      let m := m.fresh
      let (p, a) := l[K]!
      let near := nbrs[p.K].filterMap fun t => if mem S0 t then none else some (t, l[t.val]!.2.b, l[t.val]!.2.news)
      match p.whiteKing near 0 a.w (ByteArray.emptyWithCapacity 32768) with
      | (w, cw) =>
        if round = 0 then
          /- the first time everything has to be looked at -/
          let w := (squares m.O).foldl (p.takes S m) w
          let w := ((squares m.V).flatMap (S.steps m p.K)).foldl p.goes w
          match p.white betweens a.b (words 4096 all) 0 w (ByteArray.emptyWithCapacity 32768) with
          | (w, _) => if p.hit then (p, { a with w := w, news := words 4096 0, more := true }) else (p, { p.settle betweens a.b w (words 4096 all) (words 4096 0) false with more := true })
        else if p.hit then (p, { a with w := w, news := words 4096 0, more := false })
        else (p, p.settle betweens a.b w cw (words 4096 0) false)).map (·.get)
    let r := r.toArray
    if r.any fun e => e.2.more then go r (round + 1) else r
  let l := go (blocks.map fun (p, b, w) => (p, ⟨b, w, words 4096 all, true⟩)) 0
  ⟨l.map (·.2.b), l.map (·.2.w)⟩

/-! ## White has two knights, and Black waits -/

/-- What `wait` needs again and again. -/
structure Still where
  /-- Where pawns stand. -/
  S : UInt64
  V : UInt64
  O : UInt64
  /-- Which squares Black's pawns attack, and White's. -/
  hits : UInt64
  seen : UInt64
  outs : List Shelf.March
  /-- White takes the pawn on that square. -/
  fewer : List (Square × Shelf.Turn)
  downs : List (UInt64 × ByteArray)
  /-- Black's king takes the pawn on that square. -/
  takes : List (Square × ByteArray)
  /-- Black's answers at once -/
  ans : Shelf.Ready

/-- Can the kings and White's second knight stand there? -/
@[inline] def Still.stands (p : Still) (K k Y : Square) : Bool := !(K = k || mem near[K] k || mem p.S K || mem p.S k || mem p.S Y || Y = K || Y = k)

/-- White is to move: everything that leads to other tables. -/
def Still.first (p : Still) (K k Y : Square) : UInt64 :=
  let men := p.V ||| single K ||| single k ||| single Y
  if mem p.seen k || mem leap[k] Y then 0 else
  let l := ~~~(p.O ||| men ||| leap[k])
  let l := p.outs.foldl (fun l e => if e.path &&& men != 0 then l else l &&& e.word K k Y) l
  p.fewer.foldl (fun l e =>
    let l := if mem near[K] e.1 && !mem near[k] e.1 then l &&& (single e.1 ||| e.2.word e.1 k Y) else l
    let l := if mem leap[Y] e.1 then l &&& (single e.1 ||| e.2.word K k e.1) else l
    if mem (e.2.word K k Y) e.1 then l else l &&& ~~~leap[e.1]) l

/-- The first words: `w` as above, `fix` what Black can do without a move to this table, `b` everything. -/
partial def Still.start (p : Still) (i : Nat) (b w fix : ByteArray) : ByteArray × ByteArray × ByteArray :=
  if i ≥ 262144 then (b, w, fix) else
  let K := square (i / 4096)
  let k := square (i / 64)
  let Y := square i
  if !p.stands K k Y then p.start (i + 1) (push8 b 0) (push8 w 0) (push8 fix 0) else
  let free := ~~~(p.S ||| single K ||| single k ||| single Y)
  let w := push8 w (p.first K k Y)
  if mem p.hits K then p.start (i + 1) (push8 b 0) w (push8 fix 0) else
  let h := p.downs.foldl (fun h e => if e.1 &&& (single K ||| single k ||| single Y) == 0 then h ||| (rd8 e.2 i &&& ~~~e.1) else h) 0
  let h := p.takes.foldl (fun h e => if mem near[k] e.1 && !mem near[K] e.1 && decide (e.1 ≠ Y) then h ||| less (rd8 e.2 (code K e.1 Y)) e.1 else h) h
  let h := if free &&& ~~~h == 0 then h else h ||| p.ans.word (~~~free) K k Y
  p.start (i + 1) (push8 b free) w (push8 fix (h &&& free))

@[inline] def Still.word (p : Still) (b : @& ByteArray) (K : Square) (i : Nat) : UInt64 := if mem p.hits K then all else rd8 b i

/-- White is to move: his king and his knights. -/
partial def Still.white (p : Still) (b : @& ByteArray) (i : Nat) (w : ByteArray) : ByteArray :=
  if i ≥ 262144 then w else
  let l := rd8 w i
  if l == 0 then p.white b (i + 1) w else
  let K := square (i / 4096)
  let k := square (i / 64)
  let Y := square i
  let n := l &&& ~~~hop (~~~(p.S ||| single K ||| single k ||| single Y ||| p.word b K i))
  let n := nbrs[K].foldl (fun n t => if mem p.S t || mem near[k] t || decide (t = Y) then n else n &&& (single t ||| p.word b t (code t k Y))) n
  let n := jumpsOf[Y].foldl (fun n e => if mem p.S e.1 || decide (e.1 = K) || decide (e.1 = k) then n else n &&& (single e.1 ||| p.word b K (code K k e.1))) n
  p.white b (i + 1) (if n == l then w else set8 w i n)

/-- Black is to move: his king. -/
partial def Still.black (p : Still) (w fix : @& ByteArray) (i : Nat) (b : ByteArray) (more : Bool) : ByteArray × Bool :=
  if i ≥ 262144 then (b, more) else
  let l := rd8 b i
  let h := rd8 fix i
  if l &&& ~~~h == 0 then p.black w fix (i + 1) b more else
  let K := square (i / 4096)
  let k := square (i / 64)
  let Y := square i
  let h := nbrs[k].foldl (fun h t => if mem p.S t || mem near[K] t || decide (t = Y) then h else h ||| less (rd8 w (code K t Y)) t) h
  let n := l &&& h
  if n == l then p.black w fix (i + 1) b more else p.black w fix (i + 1) (set8 b i n) true

partial def Still.settle (p : Still) (fix : @& ByteArray) (b w : ByteArray) : ByteArray × ByteArray :=
  let w := p.white b 0 w
  match p.black w fix 0 b false with
  | (b, more) => if more then p.settle fix b w else (b, w)

/-- The table for `m`: White has two knights. (Otherwise it's empty.) -/
def wait (S : Shelf) (m : Key) : Wait :=
  if m.x ≠ .knight || m.y ≠ .knight || m.z ≠ .pawn then ⟨.empty, .empty⟩ else
  let p : Still := { S := m.V ||| m.O, V := m.V, O := m.O, hits := hitsB m.O, seen := hitsW m.V
                     outs := (squares m.V).flatMap (S.goesW m), fewer := (squares m.O).map fun t => (t, S.turn (m.hit t))
                     downs := (squares m.O).flatMap (S.goesB m), takes := (squares m.V).map fun t => (t, S.waitW (m.lose t))
                     ans := S.ready m }
  let size := 8 * 262144
  match p.start 0 (ByteArray.emptyWithCapacity size) (ByteArray.emptyWithCapacity size) (ByteArray.emptyWithCapacity size) with
  | (b, w, fix) => match p.settle fix b w with
    | (b, w) => ⟨b, w⟩

end Make

end Solve
