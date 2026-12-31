import Further.Scene
import Further.Quick

/-!
# What the tables say, and when they can be believed

The tables say in which scenes Black holds, that is, White doesn't win. They can be believed (`Claims.Keeps`) if

* for each scene with White to move, each of his moves leads to a scene that the tables claim as well, or to one where Black has an answer at once;
* for each scene with Black to move, he has a move to a scene that they claim.

If a black pawn becomes a queen while Black still has his man, the new queen stays where she is, on the first rank: she is a bit of `O` there
(`foot`). She stands in the way, and she can be taken; White's king can't go where she attacks it (`stays`); and if Black loses his man, she takes his place (`heir`).

Many scenes are looked at all at once: if Black has a queen or a knight, all squares of that man (`whiteQ`, `blackQ`),
otherwise all squares of White's man (`whiteA`, `blackA`). The words here only say what has to be checked; that this is enough is proven in
`Further/Duel.lean` and `Further/Solo.lean`.
-/

namespace Solve

/-- What holds against the moves of a queen holds against those of a rook and of a bishop, too. -/
def cov : Kind → Kind
  | .rook => .queen
  | .bishop => .queen
  | x => x

/-- If Black has a man, `z`, then the queen's tables are there for the rook and the bishop, too. If he has none (`pawn`), each kind has its own:
    against a queen Black is stalemated more often. -/
def tie (z x : Kind) : Kind := if z = .pawn then x else cov x
/-- For which of White's men does a table with `x` stand? -/
def like (x : Kind) : List Kind := if x = .queen then [.queen, .rook, .bishop] else [x]
/-- What a white pawn can become. -/
def news : List Kind := [.queen, .rook, .bishop, .knight]

/-- What a table is about: White's two men (`pawn`: there is none), Black's man, White's pawns, Black's pawns (on the first rank: queens who stay there). -/
structure Key where
  x : Kind
  y : Kind
  z : Kind
  V : UInt64
  O : UInt64
  deriving DecidableEq, Repr, Inhabited

namespace Key
/-- White has only his king. -/
def bare (m : Key) : Bool := decide (m.x = .pawn) && decide (m.y = .pawn) && m.V == 0
def hit (m : Key) (t : Square) : Key := { m with O := Scene.less m.O t }
def lose (m : Key) (t : Square) : Key := { m with V := Scene.less m.V t }
/-- A white pawn goes from `s` to `t`. -/
def pawn (m : Key) (s t : Square) : Key := { m with V := Scene.less m.V s ||| single t, O := Scene.less m.O t }
/-- A white pawn leaves `s`, becomes a new man on `t`, and then White has only the man `z`. -/
def off (m : Key) (z : Kind) (s t : Square) : Key := ⟨z, .pawn, m.z, Scene.less m.V s, Scene.less m.O t⟩
/-- White has only the man `z` left, and the pawns. -/
def left (m : Key) (z : Kind) : Key := { m with x := z, y := .pawn }
/-- Black has lost his man, and White's is an `x`. -/
def alone (m : Key) (x : Kind) : Key := { m with x := x, z := .pawn }
/-- Now `z` is Black's man. -/
def fit (m : Key) (z : Kind) : Key := { m with x := tie z m.x, y := tie z m.y, z := z }
end Key

/-- What the tables say, for each place of White's king `K` and Black's king `k`. `b`: Black is to move, `w`: White is to move.
    `a`: Black has no man; the word has the squares of White's man `x` where Black holds (if White has none, the square of his king counts).
    `q`: Black has a queen or a knight; for each place of White's men the word has the squares of Black's man where he holds.
    The square of Black's king stands for "Black's man is gone". -/
structure Claims where
  ab : Key → Square → Square → UInt64
  aw : Key → Square → Square → UInt64
  qb : Key → Square → Square → Square → Square → UInt64
  qw : Key → Square → Square → Square → Square → UInt64
  /-- Black's man has just been made on `t`: `new m t K k` has the squares of White's man where Black holds; White is to move. -/
  new : Key → Square → Square → Square → UInt64
  /-- White has two men, and Black has only pawns: `tb m K k Y` has the squares of White's first man where Black holds; Black is to move. -/
  tb : Key → Square → Square → Square → UInt64
  /-- The same, White is to move. -/
  tw : Key → Square → Square → Square → UInt64

/-- Black is to move, and his man (if he has one) is on `q`. Do the tables claim that he holds? -/
def Claims.b (C : Claims) (m : Key) (K k X Y q : Square) : Bool :=
  if m.z ≠ .pawn then mem (C.qb m K k X Y) q else decide (m.y = .pawn) && mem (C.ab m K k) X
/-- The same, White is to move. -/
def Claims.w (C : Claims) (m : Key) (K k X Y q : Square) : Bool :=
  if m.z ≠ .pawn then mem (C.qw m K k X Y) q else decide (m.y = .pawn) && mem (C.aw m K k) X

/-- From where does Black's man `z` attack `t`? (`occ`: where somebody stands) -/
@[inline] def sees (z : Kind) (occ : UInt64) (t : Square) : UInt64 := if z = .queen then rays occ t else if z = .knight then leap[t] else 0
/-- From where does he get to one of the squares `g`? -/
@[inline] def leads (z : Kind) (occ g : UInt64) : UInt64 := if z = .queen then slides (~~~occ) g else if z = .knight then hop g else 0
/-- The same for one of White's men. -/
@[inline] def goes (z : Kind) (occ g : UInt64) : UInt64 :=
  if z = .queen then slides (~~~occ) g else if z = .knight then hop g else if z = .rook then slidesR (~~~occ) g else if z = .bishop then slidesB (~~~occ) g else 0

namespace Scene

def key (c : Scene) : Key := ⟨tie c.z c.x, tie c.z c.y, c.z, c.V, c.O⟩
/-- Where the first man stands; if there is none, that's where White's king is. -/
def pX (c : Scene) : Square := if c.x = .pawn then c.K else c.X
def pY (c : Scene) : Square := if c.y = .pawn then c.K else c.Y

end Scene

open Scene

/-- The tables claim that Black holds; Black is to move. -/
def Claims.B (C : Claims) (c : Scene) : Bool := C.b c.key c.K c.k c.pX c.pY c.q
/-- The same, White is to move. -/
def Claims.W (C : Claims) (c : Scene) : Bool := C.w c.key c.K c.k c.pX c.pY c.q

/-- Where somebody stands, besides Black's man. -/
@[inline] def menOf (m : Key) (K k X Y : Square) : UInt64 :=
  m.V ||| m.O ||| single K ||| single k ||| (if m.x = .pawn then 0 else single X) ||| (if m.y = .pawn then 0 else single Y)

/-! ## Black is to move -/

/-- Where White's men stand, without his king. -/
@[inline] def whites (m : Key) (X Y : Square) : UInt64 := m.V ||| (if m.x = .pawn then 0 else single X) ||| (if m.y = .pawn then 0 else single Y)

/-- Black has gone to `t`: what White had there is gone. What do the tables say then? -/
@[inline] def lost {α : Type} (m : Key) (K X Y t : Square) (f : Key → Square → Square → α) : α :=
  if m.x ≠ .pawn ∧ t = X then f (m.left m.y) Y K else if m.y ≠ .pawn ∧ t = Y then f (m.left m.x) X K else f (m.lose t) X Y

/-- A black pawn goes from `s` to `t`. -/
def Key.push (m : Key) (s t : Square) : Key := { m with O := Scene.less m.O s ||| single t }

/-- A black pawn on `s` moves. (On the last rank it becomes a queen that stays there.) On which squares of Black's man is that enough? -/
def pushQ (C : Claims) (m : Key) (K k X Y : Square) (men : UInt64) (s : Square) : UInt64 :=
  (match s.step (0, -1) with
    | none => 0
    | some t => if mem men t = true then 0 else
      less (C.qw (m.push s t) K k X Y) t |||
      (if s.rank = 6 ∧ mem (hitsW m.V) t = false then match s.step (0, -2) with
        | none => 0
        | some u => if mem men u then 0 else less (less (C.qw (m.push s u) K k X Y) t) u
      else 0)) |||
  gather (fun t => if mem (whites m X Y) t = true then lost m K X Y t fun m X Y => C.qw (m.push s t) K k X Y else 0)
    ([((-1 : Int), (-1 : Int)), (1, -1)].filterMap s.step)

/-- Black's king goes to `t`. -/
@[inline] def kingQ (C : Claims) (m : Key) (K X Y t : Square) : UInt64 :=
  if mem m.O t || mem near[K] t || decide (t = K) then 0 else less (lost m K X Y t fun m X Y => C.qw m K t X Y) t
/-- Black's man takes the man on `t`. -/
@[inline] def takeQ (C : Claims) (m : Key) (K k X Y : Square) (men : UInt64) (t : Square) : UInt64 :=
  if mem (lost m K X Y t fun m X Y => C.qw m K k X Y) t then sees m.z men t else 0

/-- Black's queens that stay where they are. -/
@[inline] def Key.stay (m : Key) : UInt64 := m.O &&& 0xFF
/-- A queen on `v` attacks `t` if nobody stands in between. `men`: everybody but Black's man. For which squares of that man does she attack it? -/
def past (men : UInt64) (v t : Square) : UInt64 := gather (fun e => if e.1 = t ∧ e.2 &&& men = 0 then ~~~e.2 else 0) (rides .queen 0 v)
/-- One of these queens attacks White's king: that can't be. Or she takes the last man that he has besides his king. -/
def stays (m : Key) (men : UInt64) (K X Y : Square) : UInt64 :=
  if m.stay = 0 then 0 else
  gather (fun v => past men v K ||| gather (fun t => if less (whites m X Y) t = 0 then past men v t else 0) (squares (whites m X Y))) (squares m.stay)

/-- On which squares of his man does Black have a move to a scene that the tables claim? (Or White would be in check: that can't be.) -/
def blackQ (C : Claims) (m : Key) (K k X Y : Square) : UInt64 :=
  let men := menOf m K k X Y
  if mem (hitsB m.O) K then all else
    sees m.z men K |||
    gather (kingQ C m K X Y) nbrs[k] |||
    leads m.z men (C.qw m K k X Y &&& ~~~men) |||
    gather (takeQ C m K k X Y men) (squares (whites m X Y)) |||
    gather (pushQ C m K k X Y men) (squares m.O) |||
    stays m men K X Y

/-- Black has lost his man, but he has a queen on the first rank, on `v`. She is his man now. -/
def Key.next (m : Key) (v : Square) : Key := { m with z := .queen, O := less m.O v }
/-- Do the tables claim then that he holds? -/
def heir (C : Claims) (m : Key) (K k X Y : Square) : Bool := (squares m.stay).any fun v => mem (C.qb (m.next v) K k X Y) v

/-- White has just made a new man. On which squares of his man can Black take it (or the other one) at once, or hold in another way? -/
def answers (C : Claims) (m : Key) (K k X Y : Square) : UInt64 :=
  let men := menOf m K k X Y
  sees m.z men K ||| gather (fun t => if mem near[k] t then kingQ C m K X Y t else 0) [X, Y] ||| gather (takeQ C m K k X Y men) [X, Y] ||| C.qb m K k X Y

/-! ## White is to move -/

/-- White has gone to `t`. If Black's man stood there, he is gone: then the bit of Black's king says what holds without him. -/
@[inline] def after (w : UInt64) (k t : Square) : UInt64 := less w t ||| (if mem w k then single t else 0)

theorem mem_after {w : UInt64} {k t q : Square} : mem (after w k t) q = true ↔ (q ≠ t ∧ mem w q = true) ∨ (q = t ∧ mem w k = true) := by
  simp only [after, mem_or, mem_less, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro (⟨h, ne⟩ | h)
    · exact Or.inl ⟨fun e => ne e.symm, h⟩
    · split at h
      · rename_i hk; simp only [mem_single, decide_eq_true_eq] at h; exact Or.inr ⟨h.symm, hk⟩
      · simp at h
  · rintro (⟨ne, h⟩ | ⟨rfl, h⟩)
    · exact Or.inl ⟨h, fun e => ne e.symm⟩
    · right; simp [h]

/-- A white pawn on `s` becomes a new man on `t`. -/
def newQ (C : Claims) (m : Key) (K k X s t : Square) : UInt64 :=
  if m.y ≠ .pawn then 0
  else if m.x = .pawn then answers C (m.off .queen s t) K k t K &&& answers C (m.off .knight s t) K k t K
  else answers C { m.off m.x s t with y := .queen } K k X t &&& answers C { m.off m.x s t with y := .knight } K k X t

/-- A white pawn on `s` takes Black's man on `t`. Does Black hold then? -/
def noQueen (C : Claims) (m : Key) (K k X s t : Square) : Bool :=
  if m.y ≠ .pawn then false
  else if t.rank ≠ 7 then (like m.x).all fun x => mem (C.ab ((m.pawn s t).alone x) K k) X
  else decide (m.x = .pawn) && news.all fun u => mem (C.ab ((m.off u s t).alone u) K k) t

/-- A white pawn on `s` moves. -/
def pawnQ (C : Claims) (m : Key) (K k X Y s : Square) : UInt64 :=
  let men := menOf m K k X Y
  (match s.step (0, 1) with
    | none => all
    | some t => if mem men t then all else single t ||| (if t.rank = 7 then newQ C m K k X s t else C.qb (m.pawn s t) K k X Y)) &&&
  (if s.rank = 1 then match s.step (0, 1), s.step (0, 2) with
    | some u, some t => if mem men u || mem men t then all else single u ||| single t ||| C.qb (m.pawn s t) K k X Y
    | _, _ => all else all) &&&
  every (fun t => if mem m.O t then (if t.rank = 7 then newQ C m K k X s t else C.qb (m.pawn s t) K k X Y) else if mem men t then all else
      ~~~single t ||| (if noQueen C m K k X s t then single t else 0))
    ([((-1 : Int), (1 : Int)), (1, 1)].filterMap s.step) all

/-- On which squares of Black's man does every move of White lead to a scene where the tables say that Black holds? -/
def whiteQ (C : Claims) (m : Key) (K k X Y : Square) : UInt64 :=
  let kings := every (fun t => if mem near[k] t || mem m.V t || (decide (m.x ≠ .pawn) && decide (t = X)) || (decide (m.y ≠ .pawn) && decide (t = Y)) then all else
    after (C.qb (m.hit t) t k (if m.x = .pawn then t else X) (if m.y = .pawn then t else Y)) k t) nbrs[K] all
  let manX := if m.x = .pawn then kings else every (fun e => if e.1 = K || e.1 = k || mem m.V e.1 || mem e.2 K || mem e.2 k || (decide (m.y ≠ .pawn) && (decide (e.1 = Y) || mem e.2 Y)) then all else
    e.2 ||| after (C.qb (m.hit e.1) K k e.1 Y) k e.1) (rides m.x (m.V ||| m.O) X) kings
  let manY := if m.y = .pawn then manX else every (fun e => if e.1 = K || e.1 = k || mem m.V e.1 || mem e.2 K || mem e.2 k || (decide (m.x ≠ .pawn) && (decide (e.1 = X) || mem e.2 X)) then all else
    e.2 ||| after (C.qb (m.hit e.1) K k X e.1) k e.1) (rides m.y (m.V ||| m.O) Y) manX
  every (pawnQ C m K k X Y) (squares m.V) manY

/-- Where does a man have to stand so that White's man doesn't attack `k`? (`l`: where White's man can go; `stop`: who stands in his way.) -/
def cover (l : List (Square × UInt64)) (stop : UInt64) (k : Square) : UInt64 := every (fun e => if e.1 = k && e.2 &&& stop == 0 then e.2 else all) l all

/-- On which squares of his man isn't Black in check? -/
def quietQ (m : Key) (K k X Y : Square) : UInt64 :=
  if mem (hitsW m.V) k then 0 else
    (if m.x = .pawn then all else cover (rides m.x (m.V ||| m.O) X) (single K ||| (if m.y = .pawn then 0 else single Y)) k) &&&
    (if m.y = .pawn then all else cover (rides m.y (m.V ||| m.O) Y) (single K ||| (if m.x = .pawn then 0 else single X)) k)

/-! ## Black has no man -/

/-- Black has gone to `t`, and White has at most one man. For which of his squares do the tables claim that Black holds then? (`f`: the word after that) -/
@[inline] def lostA (m : Key) (K t : Square) (f : Key → UInt64) : UInt64 :=
  less (f (m.lose t)) t ||| (if m.x ≠ .pawn ∧ mem (f (m.left .pawn)) K = true then single t else 0)

/-- Black's king goes to `t`. -/
@[inline] def kingA (C : Claims) (m : Key) (K t : Square) : UInt64 :=
  if mem m.O t || mem near[K] t || decide (t = K) then 0 else lostA m K t fun m => C.aw m K t

/-- A black pawn has gone from `s` to `t` and is a queen or a knight now. -/
def crownA (C : Claims) (m : Key) (K k s t : Square) : UInt64 :=
  C.new { m.fit .queen with O := less m.O s } t K k ||| C.new { m.fit .knight with O := less m.O s } t K k

/-- A black pawn on `s` moves. For which squares of White's man is that enough? -/
def pushA (C : Claims) (m : Key) (K k s : Square) : UInt64 :=
  let men := m.V ||| m.O ||| single K ||| single k
  (match s.step (0, -1) with
    | none => 0
    | some t => if mem men t then 0 else
      if t.rank = 0 then less (crownA C m K k s t) t else
      less (C.aw (m.push s t) K k) t |||
      (if s.rank = 6 ∧ mem (hitsW m.V) t = false then match s.step (0, -2) with
        | none => 0
        | some u => if mem men u then 0 else less (less (C.aw (m.push s u) K k) t) u
      else 0)) |||
  gather (fun t => if mem m.O t || decide (t = K) || decide (t = k) then 0 else
      if t.rank = 0 then (if m.x ≠ .pawn ∧ mem (crownA C (m.left .pawn) K k s t) K = true then single t else 0)
      else if mem m.V t then C.aw ((m.lose t).push s t) K k
      else if m.x ≠ .pawn ∧ mem (C.aw ((m.left .pawn).push s t) K k) K = true then single t else 0)
    ([((-1 : Int), (-1 : Int)), (1, -1)].filterMap s.step)

/-- For which squares of White's man does Black have a move to a scene that the tables claim? (Or White would be in check: that can't be.) -/
def blackA (C : Claims) (m : Key) (K k : Square) : UInt64 :=
  if mem (hitsB m.O) K then all else gather (kingA C m K) nbrs[k] ||| gather (pushA C m K k) (squares m.O)

/-- For which squares of White's man isn't Black in check? -/
def quietA (m : Key) (K k : Square) : UInt64 :=
  if mem (hitsW m.V) k then 0 else if m.x = .pawn then all else ~~~goes m.x (m.V ||| m.O ||| single K) (single k)

/-- White has just made a new man `u` on `t`; he has another one, `x`. For which squares of that one does Black have an answer?
    His king takes one of the two, or a pawn takes the older one, or a pawn becomes a queen or a knight and the tables for two white men say that he holds.
    (`n`: what is there besides) -/
def answerA (C : Claims) (n : Key) (K k t : Square) (x u : Kind) : UInt64 :=
  (if mem near[k] t && !mem near[K] t then C.aw (n.left x) K t else 0) |||
  gather (fun X => if !mem near[K] X && mem (C.aw (n.left u) K X) t then single X else 0) nbrs[k] |||
  gather (fun s =>
      gather (fun X => if (if X.rank = 0 then mem (crownA C (n.left u) K k s X) t else mem (C.aw ((n.left u).push s X) K k) t) then single X else 0)
        ([((-1 : Int), (-1 : Int)), (1, -1)].filterMap s.step) |||
      (match s.step (0, -1) with
        | none => 0
        | some v => if v.rank = 0 ∧ mem (n.V ||| n.O ||| single K ||| single k ||| single t) v = false then
            gather (fun X => if X ≠ v ∧ (mem (C.qw { n with x := cov x, y := cov u, z := .queen, O := less n.O s } K k X t) v = true ∨
              mem (C.qw { n with x := cov x, y := cov u, z := .knight, O := less n.O s } K k X t) v = true) then single X else 0) Square.all
          else 0)) (squares n.O)

/-- White has two men, the second one on `Y`, and Black has only pawns; he is to move. For which squares of the first one does he have an answer at once,
    or do the tables claim that he holds? (Or White would be in check: that can't be.) -/
def Claims.T (C : Claims) (m : Key) (K k Y : Square) : UInt64 :=
  if mem (hitsB m.O) K then all else answerA C ⟨.pawn, .pawn, .pawn, m.V, m.O⟩ K k Y m.x m.y ||| C.tb m K k Y

/-- A white pawn on `s` becomes a new man on `t`. -/
def newA (C : Claims) (m : Key) (K k s t : Square) : UInt64 :=
  if m.x = .pawn then (if news.all fun u => mem (C.ab (m.off u s t) K k) t then all else 0)
  else every (fun u => C.T { m.off m.x s t with y := u } K k t) news all

/-- White's pawn has gone from `s` over `u` to `t`. For which squares of White's man does Black hold if he takes it in passing? -/
def passA (C : Claims) (m : Key) (K k s u t : Square) : UInt64 :=
  gather (fun p => if mem m.O p then C.aw { m with V := less m.V s, O := less m.O p ||| single u } K k else 0) ([((-1 : Int), (0 : Int)), (1, 0)].filterMap t.step)

/-- A white pawn on `s` moves. -/
def pawnA (C : Claims) (m : Key) (K k s : Square) : UInt64 :=
  let men := m.V ||| m.O ||| single K ||| single k
  (match s.step (0, 1) with
    | none => all
    | some t => if mem men t then all else single t ||| (if t.rank = 7 then newA C m K k s t else C.ab (m.pawn s t) K k)) &&&
  (if s.rank = 1 then match s.step (0, 1), s.step (0, 2) with
    | some u, some t => if mem men u || mem men t then all else single u ||| single t ||| C.ab (m.pawn s t) K k ||| passA C m K k s u t
    | _, _ => all else all) &&&
  every (fun t => if mem m.O t then (if t.rank = 7 then newA C m K k s t else C.ab (m.pawn s t) K k) else all)
    ([((-1 : Int), (1 : Int)), (1, 1)].filterMap s.step) all

/-- For which squares of White's man does every move of White lead to a scene where the tables say that Black holds? -/
def whiteA (C : Claims) (m : Key) (K k : Square) : UInt64 :=
  let men := m.V ||| m.O ||| single K ||| single k
  let kings := every (fun t => if mem near[k] t || mem m.V t then all else
      if m.x = .pawn then (if mem (C.ab (m.hit t) t k) t then all else 0) else single t ||| C.ab (m.hit t) t k) nbrs[K] all
  let bad := (~~~men &&& ~~~C.ab m K k) ||| gather (fun t => if mem (C.ab (m.hit t) K k) t then 0 else single t) (squares m.O)
  every (pawnA C m K k) (squares m.V) (if m.x = .pawn then kings else kings &&& ~~~goes m.x men bad)

/-- Black has only pawns and no move, and he isn't in check: a draw. This is looked up in the rules themselves. None of his pawns may stand where it could take
    in passing. (White has at most one man, `x` on `X`.) -/
def stuck (m : Key) (K k X : Square) : Bool :=
  let b : Board := Vector.ofFn (Scene.man ⟨m.x, .pawn, .pawn, m.V, m.O, K, k, X, K, K⟩)
  m.O &&& 0xFF000000 == 0 && !b.inCheck .black && (⟨b, .black, none⟩ : Position).moves.isEmpty

/-! ## White has two men, and Black has only pawns

That happens when White gets a second man with check. Black waits, with moves of his king and his pawns, until one of them can become a queen. -/

/-- A black pawn on `s` moves, but doesn't get to the last rank. Do the tables claim that Black holds then? -/
def pushT (C : Claims) (m : Key) (K k X Y s : Square) : Bool :=
  let men := m.V ||| m.O ||| single K ||| single k ||| single X ||| single Y
  (match s.step (0, -1) with
    | none => false
    | some t => !mem men t && decide (t.rank ≠ 0) && (mem (C.tw (m.push s t) K k Y) X ||
      (decide (s.rank = 6) && !mem (hitsW m.V) t && match s.step (0, -2) with
        | none => false
        | some u => !mem men u && mem (C.tw (m.push s u) K k Y) X))) ||
  ([((-1 : Int), (-1 : Int)), (1, -1)].filterMap s.step).any fun t => mem m.V t && decide (t.rank ≠ 0) && mem (C.tw ((m.lose t).push s t) K k Y) X

/-- Black's king steps to an empty square or takes a pawn, or one of his pawns moves. -/
def blackT (C : Claims) (m : Key) (K k X Y : Square) : Bool :=
  (nbrs[k].any fun t => !(mem (m.O ||| single K ||| single X ||| single Y) t || mem near[K] t) && mem (C.tw (m.lose t) K t Y) X) ||
  (squares m.O).any (pushT C m K k X Y)

/-- Does every move of White lead to a scene where Black has an answer at once, or where the tables say that he holds? -/
def whiteT (C : Claims) (m : Key) (K k X Y : Square) : Bool :=
  let men := m.V ||| single K ||| single k
  let full := men ||| m.O ||| single X ||| single Y
  (nbrs[K].all fun t => mem near[k] t || mem (men ||| single X ||| single Y) t || mem (C.T (m.hit t) t k Y) X) &&
  ((rides m.x (m.V ||| m.O) X).all fun e => mem (men ||| single Y) e.1 || mem e.2 K || mem e.2 k || mem e.2 Y || mem (C.T (m.hit e.1) K k Y) e.1) &&
  ((rides m.y (m.V ||| m.O) Y).all fun e => mem (men ||| single X) e.1 || mem e.2 K || mem e.2 k || mem e.2 X || mem (C.T (m.hit e.1) K k e.1) X) &&
  (squares m.V).all fun s =>
    (match s.step (0, 1) with
      | none => true
      | some t => mem full t || (decide (t.rank ≠ 7) && mem (C.T (m.pawn s t) K k Y) X)) &&
    (decide (s.rank ≠ 1) || match s.step (0, 1), s.step (0, 2) with
      | some u, some t => mem full u || mem full t || mem (C.T (m.pawn s t) K k Y) X
      | _, _ => true) &&
    ([((-1 : Int), (1 : Int)), (1, 1)].filterMap s.step).all fun t => !mem m.O t || (decide (t.rank ≠ 7) && mem (C.T (m.pawn s t) K k Y) X)

/-! ## The tables keep their word -/

/-- What has to be checked. (If White has only his king, there is nothing to check.) -/
structure Claims.Keeps (C : Claims) : Prop where
  whiteQ : ∀ {m K k X Y q}, m.z ≠ .pawn → m.bare = false → mem (C.qw m K k X Y) q = true → mem (quietQ m K k X Y) q = true ∧ mem (whiteQ C m K k X Y) q = true
  blackQ : ∀ {m K k X Y q}, m.z ≠ .pawn → m.bare = false → q ≠ k → mem (C.qb m K k X Y) q = true → mem (blackQ C m K k X Y) q = true
  /-- The bit of Black's king: what holds without his man. -/
  gone : ∀ {m K k X Y}, m.z ≠ .pawn → m.bare = false → mem (C.qb m K k X Y) k = true → (m.y = .pawn ∧ ∀ x ∈ like m.x, mem (C.ab (m.alone x) K k) X = true) ∨ heir C m K k X Y = true
  whiteA : ∀ {m K k X}, m.z = .pawn → m.y = .pawn → m.bare = false → mem (C.aw m K k) X = true → mem (quietA m K k) X = true ∧ mem (whiteA C m K k) X = true
  blackA : ∀ {m K k X}, m.z = .pawn → m.y = .pawn → m.bare = false → mem (C.ab m K k) X = true → mem (blackA C m K k) X = true ∨ stuck m K k X = true
  new : ∀ {m t K k X}, m.z ≠ .pawn → m.y = .pawn → m.bare = false → mem (C.new m t K k) X = true → mem (C.qw m K k X K) t = true
  /-- Black has an answer at once, or he waits. -/
  blackT : ∀ {m K k X Y}, m.z = .pawn → m.x ≠ .pawn → m.y ≠ .pawn → mem (C.tb m K k Y) X = true →
    mem (answerA C ⟨.pawn, .pawn, .pawn, m.V, m.O⟩ K k Y m.x m.y) X = true ∨ blackT C m K k X Y = true
  whiteT : ∀ {m K k X Y}, m.z = .pawn → m.x ≠ .pawn → m.y ≠ .pawn → mem (C.tw m K k Y) X = true → mem (quietQ m K k X Y) k = true ∧ whiteT C m K k X Y = true

end Solve
