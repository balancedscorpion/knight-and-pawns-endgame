import Solver.Boards
import Std.Data.HashMap

/-!
# The solver

`solveOne` finds, for one pawn structure, where White wins for sure, for all squares of the kings and the third man at once:
for each pair of king squares a word says on which squares of the third man White wins. It works back from checkmates and from the structures
that a capture or a pawn move leads to, which have to be solved before (`Memo`). This file is only the program. That what it finds is true
is proven in `Solver/Sound.lean`.

`w` is for White to move, `b` for Black to move. The bit of White's king's own square stands for "the third man is gone".
-/

namespace Solve

/-! ## Tables -/

/-- The squares of the two kings. -/
abbrev Pair := Fin 4096
@[inline] def idx (K k : Square) : Pair := ⟨64 * K.val + k.val, by omega⟩
@[inline] def kingW (i : Pair) : Square := ⟨i.val / 64, by omega⟩
@[inline] def kingB (i : Pair) : Square := ⟨i.val % 64, by omega⟩

abbrev Words := Vector UInt64 4096

/-- The word at place `i`, eight bytes each. Where there is no such place, nothing is known. -/
@[inline] def rd (a : ByteArray) (i : Pair) : UInt64 :=
  let j := 8 * i.val
  if h : j + 7 < a.size then
    (a[j]).toUInt64 ||| (a[j+1]).toUInt64 <<< 8 ||| (a[j+2]).toUInt64 <<< 16 ||| (a[j+3]).toUInt64 <<< 24 |||
    (a[j+4]).toUInt64 <<< 32 ||| (a[j+5]).toUInt64 <<< 40 ||| (a[j+6]).toUInt64 <<< 48 ||| (a[j+7]).toUInt64 <<< 56
  else 0

def pack (v : Words) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 32768
  for x in v.toArray do
    b := b.push x.toUInt8
    b := b.push (x >>> 8).toUInt8
    b := b.push (x >>> 16).toUInt8
    b := b.push (x >>> 24).toUInt8
    b := b.push (x >>> 32).toUInt8
    b := b.push (x >>> 40).toUInt8
    b := b.push (x >>> 48).toUInt8
    b := b.push (x >>> 56).toUInt8
  return b

/-- What is known about a structure, packed. -/
structure Stored where
  w : ByteArray
  b : ByteArray
  deriving Inhabited

abbrev Memo := Std.HashMap Men Stored
def Memo.w (memo : Memo) (m : Men) : ByteArray := match memo[m]? with | some r => r.w | none => .empty
def Memo.b (memo : Memo) (m : Men) : ByteArray := match memo[m]? with | some r => r.b | none => .empty

/-! ## Ways out of a structure

Every capture and every move of a pawn leads to another structure. `table` is what is known there. -/

/-- A man goes to `t`. `path` has to be free. `occ` is what stands on the board afterwards, and `check` what White's men that stand still attack then. -/
structure Way where
  t : Square
  path : UInt64 := 0
  occ : UInt64 := 0
  check : UInt64 := 0
  table : ByteArray

def aheadB (s : Square) : List Square := [((-1 : Int), (-1 : Int)), (1, -1)].filterMap s.step
def aheadW (s : Square) : List Square := [((-1 : Int), (1 : Int)), (1, 1)].filterMap s.step

/-- Black's king takes a man that stands still. -/
def waysK (memo : Memo) (m : Men) : List Way :=
  (squares (m.W ||| m.S)).map fun t => { t, occ := m.occ &&& ~~~single t, check := guard m, table := memo.w (m.without t) }

/-- A black pawn steps ahead, one square or two. -/
def waysP (memo : Memo) (m : Men) : List Way :=
  (squares m.B).flatMap fun s => match s.step (0, -1) with
    | none => []
    | some t => if t.rank = 0 ∨ mem m.occ t = true then [] else
      { t, path := single t, occ := (m.moveB s t).occ, table := memo.w (m.moveB s t) } ::
      (if s.rank = 6 then match s.step (0, -2) with
        | none => []
        | some u => if mem m.occ u = true then [] else [{ t := u, path := single t ||| single u, occ := (m.moveB s u).occ, table := memo.w (m.moveB s u) }]
      else [])

/-- A black pawn takes a man that stands still. (If it becomes a new man that way, nothing is known.) -/
def waysC (memo : Memo) (m : Men) : List Way :=
  (squares m.B).flatMap fun s => ((aheadB s).filter fun t => mem (m.W ||| m.S) t).map fun t =>
    let n := (m.without t).moveB s t
    { t, occ := n.occ, check := guard n, table := if t.rank = 0 then .empty else memo.w n }

/-- A black pawn takes the third man on `t`. -/
def waysX (memo : Memo) (m : Men) : List Way :=
  (squares m.B).flatMap fun s => ((aheadB s).filter fun t => !mem m.occ t && t.rank ≠ 0).map fun t => { t, table := memo.w (m.moveB s t) }

/-- A black pawn takes the third man on `t` and becomes a new man there. White's king has to take him at once. -/
def waysY (memo : Memo) (m : Men) : List Way :=
  (squares m.B).flatMap fun s => ((aheadB s).filter fun t => !mem m.occ t && t.rank = 0).map fun t => { t, table := memo.b (m.without s) }

/-- A black pawn steps to `t` and becomes a new man there. White has to take him at once. -/
def waysQ (memo : Memo) (m : Men) : List Way :=
  (squares m.B).flatMap fun s => match s.step (0, -1) with
    | none => []
    | some t => if t.rank ≠ 0 ∨ mem m.occ t = true then [] else [{ t, occ := (m.without s).occ, table := memo.b (m.without s) }]

/-- White takes a pawn with his king or his third man. -/
def waysT (memo : Memo) (m : Men) : List Way := (squares m.B).map fun t => { t, occ := m.occ, table := memo.b (m.without t) }

/-- A white pawn takes or steps ahead, one square or two. (Two only where no black pawn could take it in passing.) -/
def waysW (memo : Memo) (m : Men) : List Way :=
  (squares m.W).flatMap fun s =>
    (((aheadW s).filter fun t => mem m.B t && t.rank ≠ 7).map fun t => { t, table := memo.b ((m.without t).moveW s t) }) ++
    (match s.step (0, 1) with
      | none => []
      | some t => if t.rank = 7 ∨ mem m.occ t = true then [] else
        { t, path := single t, table := memo.b (m.moveW s t) } ::
        (if s.rank = 1 ∧ mem (threat m) t = false then match s.step (0, 2) with
          | none => []
          | some u => if mem m.occ u = true then [] else [{ t := u, path := single t ||| single u, table := memo.b (m.moveW s u) }]
        else []))

/-- What stands still after a white pawn on `s` has become a queen. She is the third man from then on, and White's knight stands still where he is, on `S`. -/
def Men.crown (m : Men) (s : Square) (S : UInt64) : Men := { m.without s with S := S, queen := true }

/-- A white pawn becomes a queen on `t`. White's knight stands on `path`, or he is gone. -/
def waysN (memo : Memo) (posts : List Square) (m : Men) : List Way :=
  if m.queen = true ∨ m.S ≠ 0 then [] else (squares m.W).flatMap fun s => match s.step (0, 1) with
    | none => []
    | some t => if t.rank ≠ 7 ∨ mem m.occ t = true then [] else
      { t, table := memo.b (m.crown s 0) } :: (posts.filter fun n => n ≠ t).map fun n => { t, path := single n, table := memo.b (m.crown s (single n)) }

/-! ## What the ways out mean for each square of the third man -/

/-- White's king goes from `K` to `t`. No third man before (`K`) is no third man afterwards (`t`). -/
@[inline] def along (x : UInt64) (K t : Square) : UInt64 := (x &&& ~~~(single K ||| single t)) ||| (if mem x t then single K else 0)
/-- Black's king goes to `t`. If the third man stood there, he is gone. -/
@[inline] def taken (x : UInt64) (K t : Square) : UInt64 := if mem x K then x ||| single t else x

@[inline] def wordK (queen : Bool) (K k : Square) (e : Way) : UInt64 :=
  if mem near[k] e.t && !mem near[K] e.t && !mem e.check e.t then rd e.table (idx K e.t) ||| hitsOf queen e.occ K e.t else all
@[inline] def wordP (queen : Bool) (K k : Square) (e : Way) : UInt64 :=
  if mem e.path K || mem e.path k then all else rd e.table (idx K k) ||| hitsOf queen e.occ K k ||| e.path
@[inline] def wordC (queen : Bool) (K k : Square) (e : Way) : UInt64 :=
  if mem e.check k then all else rd e.table (idx K k) ||| hitsOf queen e.occ K k
@[inline] def wordX (K k : Square) (e : Way) : UInt64 :=
  if mem (rd e.table (idx K k)) K then all else ~~~single e.t
@[inline] def wordY (K k : Square) (e : Way) : UInt64 :=
  if mem near[K] e.t && mem (rd e.table (idx e.t k)) e.t then all else ~~~single e.t
@[inline] def wordQ (queen : Bool) (K k : Square) (e : Way) : UInt64 :=
  if e.t = K ∨ e.t = k then all else
    (if mem near[K] e.t then along (rd e.table (idx e.t k)) K e.t else 0) |||
    (if mem (rd e.table (idx K k)) e.t then hitsOf queen (e.occ ||| single k) K e.t else 0) |||
    hitsOf queen (e.occ ||| single e.t) K k ||| single e.t
@[inline] def wordT (queen : Bool) (K k : Square) (e : Way) : UInt64 :=
  (if mem near[K] e.t then along (rd e.table (idx e.t k)) K e.t else 0) |||
  (if mem (rd e.table (idx K k)) e.t then hitsOf queen (e.occ ||| single k) K e.t else 0)
@[inline] def wordW (K k : Square) (e : Way) : UInt64 :=
  if mem e.path K || mem e.path k then 0 else rd e.table (idx K k) &&& ~~~e.path
@[inline] def wordN (K k : Square) (e : Way) : UInt64 :=
  if e.t = K ∨ e.t = k ∨ mem (rd e.table (idx K k)) e.t = false then 0 else if e.path == 0 then single K else e.path

/-- The squares that are in `acc` and in every `f e`. -/
@[specialize] def every {α : Type} (f : α → UInt64) : List α → UInt64 → UInt64
  | [], acc => acc
  | e :: l, acc => if acc == 0 then 0 else every f l (acc &&& f e)

/-! ## Inside one structure -/

/-- For each square of White's king a set of squares of Black's king. -/
abbrev Rows := Vector UInt64 64
def noRows : Rows := Vector.replicate 64 0
def noWords : Words := Vector.replicate 4096 0

structure Setting where
  men : UInt64
  /-- Black's king can't go there. -/
  stop : UInt64
  queen : Bool
  /-- Black to move: where all ways out are fine for White, and it isn't stalemate. -/
  outB : Words
  /-- White to move: where he has a way out that wins. -/
  outW : Words
  /-- If the third man is a queen: from where she attacks a square, by White's king and that square. -/
  hit : Words

/-- There is a legal step for Black's king, wherever the third man is in this set. -/
def freeK (queen : Bool) (K : Square) (bad : UInt64) : List Square → UInt64 → UInt64
  | [], acc => acc
  | t :: l, acc => if acc == all then all else freeK queen K bad l (if mem bad t then acc else acc ||| ~~~reach queen t ||| single K)
/-- There is a legal step for one of Black's pawns: a step to `t`, and the third man isn't on a line with the king. -/
def freeP (queen : Bool) (K k : Square) : List Square → UInt64 → UInt64
  | [], acc => acc
  | t :: l, acc => freeP queen K k l (if t = K ∨ t = k then acc else acc ||| (~~~single t &&& (~~~reach queen k ||| single K)))

def hitWords (men : UInt64) : Words := Vector.ofFn fun i => hitsOf true men (kingW i) (kingB i)

@[inline] def hitAt (queen : Bool) (hit : Words) (K t : Square) : UInt64 := if queen then hit[idx K t] else leap[t] &&& ~~~single K

def outWordB (memo : Memo) (m : Men) (hit : Words) : Words :=
  let men := m.occ; let g := guard m; let c := threat m; let stop := men ||| g
  let eK := waysK memo m; let eP := waysP memo m; let eC := waysC memo m; let eX := waysX memo m; let eY := waysY memo m; let eQ := waysQ memo m
  let steps := (squares m.B).filterMap fun s => (s.step (0, -1)).filter fun t => !mem men t
  Vector.ofFn fun i =>
    let K := kingW i; let k := kingB i
    if K = k ∨ mem men K = true ∨ mem men k = true ∨ mem near[K] k = true ∨ mem c K = true then 0 else
      let ok := every (wordC m.queen K k) eC (every (wordK m.queen K k) eK (~~~(men ||| single k)))
      if mem g k then ok else
        let ok := every (wordP m.queen K k) eP (every (wordX K k) eX (every (wordY K k) eY (every (wordQ m.queen K k) eQ ok)))
        if ok == 0 then 0 else ok &&& freeP m.queen K k steps (freeK m.queen K (stop ||| near[K]) nbrs[k] (hitAt m.queen hit K k))

def outWordW (memo : Memo) (posts : List Square) (m : Men) : Words :=
  let men := m.occ
  let eT := waysT memo m; let eW := (waysW memo m).filter fun e => e.table.size ≠ 0; let eN := (waysN memo posts m).filter fun e => e.table.size ≠ 0
  Vector.ofFn fun i =>
    let K := kingW i; let k := kingB i
    if K = k ∨ mem men K = true ∨ mem men k = true ∨ mem near[K] k = true then 0 else
      (gather (wordT m.queen K k) eT ||| gather (wordW K k) eW ||| gather (wordN K k) eN) &&& ~~~(men ||| single k)

def setting (memo : Memo) (posts : List Square) (m : Men) : Setting :=
  let hit := if m.queen then hitWords m.occ else noWords
  { men := m.occ, stop := m.occ ||| guard m, queen := m.queen, hit, outB := outWordB memo m hit, outW := outWordW memo posts m }

/-- Wherever Black's king goes, White wins or it's illegal. -/
def kingsB (S : Setting) (w : Words) (K : Square) (bad : UInt64) : List Square → UInt64 → UInt64
  | [], acc => acc
  | t :: l, acc => if acc == 0 then 0 else kingsB S w K bad l (if mem bad t then acc else acc &&& (taken w[idx K t] K t ||| hitAt S.queen S.hit K t))

/-- A knight's leaps from all squares of a set at once. -/
@[inline] def hop (b : UInt64) : UInt64 :=
  let a : UInt64 := 0xFEFEFEFEFEFEFEFE; let h : UInt64 := 0x7F7F7F7F7F7F7F7F; let ab : UInt64 := 0xFCFCFCFCFCFCFCFC; let gh : UInt64 := 0x3F3F3F3F3F3F3F3F
  (b <<< 17 &&& a) ||| (b <<< 15 &&& h) ||| (b <<< 10 &&& ab) ||| (b <<< 6 &&& gh) ||| (b >>> 17 &&& h) ||| (b >>> 15 &&& a) ||| (b >>> 10 &&& gh) ||| (b >>> 6 &&& ab)

/-- From where the third man gets to the squares `x`. -/
@[inline] def comes (S : Setting) (K k : Square) (x : UInt64) : UInt64 :=
  if S.queen then slides (~~~(S.men ||| single K ||| single k)) x else hop x

/-- What is known so far: `now` in all, `new` since the last round, and `rows` where that is. -/
structure Known where
  now : Words
  new : Words
  rows : Rows

@[inline] def Known.add (s : Known) (K k : Square) (x : UInt64) : Known :=
  let old := s.now[idx K k]
  let fresh := x &&& ~~~old
  if fresh == 0 then s else
    match s with
    | ⟨now, new, rows⟩ => ⟨now.set (idx K k) (old ||| fresh), new.set (idx K k) fresh, rows.set K (rows[K] ||| single k)⟩

def lookB (S : Setting) (w : Words) (K k : Square) (s : Known) : Known :=
  let x := S.outB[idx K k] &&& ~~~s.now[idx K k]
  if x == 0 then s else s.add K k (kingsB S w K (S.stop ||| near[K]) nbrs[k] x)

/-- White moves to a place where Black is to move and lost: with his third man, or with his king. -/
def lookW (S : Setting) (b : Words) (K k : Square) (s : Known) : Known :=
  let x := b[idx K k]
  let s := s.add K k (comes S K k (x &&& ~~~single K) &&& ~~~(S.men ||| single k ||| single K))
  nbrs[K].foldl (fun s t => if mem S.men t || mem near[k] t || t = k then s else s.add t k (along x t K &&& ~~~(S.men ||| single k))) s

def places : Vector Square 64 := Vector.ofFn fun (i : Square) =>
  (Square.all.find? fun s => ((single s * 0x03f79d71b4cb0a89) >>> 58).toNat = i.val).getD i
/-- The lowest square of a set. (Nothing depends on that: it's only the order in which the solver looks around.) -/
@[inline] def lowest (x : UInt64) : Square :=
  let i := (((x &&& (0 - x)) * 0x03f79d71b4cb0a89) >>> 58).toNat
  if h : i < 64 then places[i] else ⟨0, by decide⟩

@[specialize] def eachBit {σ : Type} (f : Square → σ → σ) : Nat → UInt64 → σ → σ
  | 0, _, s => s
  | n + 1, x, s => if x == 0 then s else eachBit f n (x &&& (x - 1)) (f (lowest x) s)
@[specialize] def eachPair {σ : Type} (f : Square → Square → σ → σ) (rows : Rows) (s : σ) : σ :=
  Square.all.foldl (fun s K => eachBit (f K) 64 rows[K] s) s

/-- A set of squares and their neighbors. -/
def spread (b : UInt64) : UInt64 :=
  let a : UInt64 := 0xFEFEFEFEFEFEFEFE; let h : UInt64 := 0x7F7F7F7F7F7F7F7F
  let r := b ||| (b <<< 1 &&& a) ||| (b >>> 1 &&& h)
  r <<< 8 ||| r >>> 8 ||| (b <<< 1 &&& a) ||| (b >>> 1 &&& h)

def Rows.none (r : Rows) : Bool := r.all (· == 0)

/-- Black's positions from White's, White's from Black's, until nothing new turns up. -/
def rounds (S : Setting) : Nat → Rows → Known → Known → Words × Words
  | 0, _, w, b => (w.now, b.now)
  | f + 1, todo, w, b =>
    let b := eachPair (lookB S w.now) todo { b with rows := noRows }
    if b.rows.none then (w.now, b.now) else
    let w := eachPair (lookW S b.new) b.rows { w with rows := noRows }
    if w.rows.none then (w.now, b.now) else rounds S f (w.rows.map spread) w b

def everyPair : List Pair := List.finRange 4096

/-- Packs the words, and looks whether nothing got lost. -/
def keep (v : Words) : ByteArray :=
  let p := pack v
  if everyPair.all fun i => rd p i == v[i] then p else .empty

/-- 49 rounds at most: so the 50-move rule can't get in the way. -/
def solveOne (memo : Memo) (posts : List Square) (m : Men) : Stored :=
  if m.W &&& m.B == 0 && m.W &&& m.S == 0 && m.B &&& m.S == 0 then
    let S := setting memo posts m
    let r := rounds S 49 (Vector.replicate 64 all) ⟨S.outW, noWords, noRows⟩ ⟨noWords, noWords, noRows⟩
    { w := keep r.1, b := keep r.2 }
  else { w := .empty, b := .empty }

end Solve
