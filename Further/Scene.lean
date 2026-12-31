import Solver.Moves
import Solver.White
import Further.Bare
import Further.Sight

/-!
# Scenes: few men of White's, one man and pawns of Black's

To show that White doesn't win, we need positions in which Black has a queen (or a knight), too, and White has made new men.
A `Scene` says who stands where: White's king, up to two more men, pawns; Black's king, maybe one more man, pawns.
This file says how a scene changes with a move: all that White can do (`white_cases`), and what Black may do (`king_move`, `man_move`, `pawn_step`, …).
-/

namespace Solve

/-- A legal move: it's among those that are tried, and the king isn't in check afterwards. -/
theorem moves_of {p q : Position} (h : q ∈ p.moves) : ∃ mv ∈ p.tries, q = p.play mv ∧ q.board.inCheck p.turn = false := by
  obtain ⟨mv, hm, r⟩ := List.mem_filterMap.1 h
  simp only [Position.result] at r
  split at r
  · cases r
  · rename_i legal
    have e := Option.some.inj r
    exact ⟨mv, hm, e.symm, by rw [← e]; exact Bool.eq_false_iff.2 legal⟩

/-- What a bit of `O` on `s` stands for: a black pawn. On the first rank, where a pawn can't stand, it is a queen: a pawn has become that queen there,
    while Black still had his man, and she stays where she is. -/
def foot (s : Square) : Man := ⟨.black, if s.rank = 0 then .queen else .pawn⟩

theorem foot_pawn {s : Square} (h : s.rank ≠ 0) : foot s = ⟨.black, .pawn⟩ := by rw [foot, ite_eq_right h]
theorem foot_queen {s : Square} (h : s.rank = 0) : foot s = ⟨.black, .queen⟩ := by rw [foot, ite_eq_left h]
theorem foot_side {s : Square} : (foot s).side = .black := rfl
theorem foot_king {s : Square} : (foot s).kind ≠ .king := by unfold foot; split <;> simp

/-- White has his king on `K`, up to two more men (`x` on `X` and `y` on `Y`; `pawn` means there is none) and pawns on `V`.
    Black has his king on `k`, one more man (`z` on `q`; `pawn` means there is none) and pawns on `O` (on the first rank: queens that stay there, see `foot`). -/
structure Scene where
  x : Kind
  y : Kind
  z : Kind
  V : UInt64
  O : UInt64
  K : Square
  k : Square
  X : Square
  Y : Square
  q : Square

namespace Scene

/-- Who stands on `s`? -/
def man (c : Scene) (s : Square) : Option Man :=
  if s = c.K then some ⟨.white, .king⟩
  else if s = c.k then some ⟨.black, .king⟩
  else if c.x ≠ .pawn ∧ s = c.X then some ⟨.white, c.x⟩
  else if c.y ≠ .pawn ∧ s = c.Y then some ⟨.white, c.y⟩
  else if c.z ≠ .pawn ∧ s = c.q then some ⟨.black, c.z⟩
  else if mem c.V s = true then some ⟨.white, .pawn⟩
  else if mem c.O s = true then some (foot s)
  else none

/-- No two men on one square, and White has only one king. -/
structure Fits (c : Scene) : Prop where
  kings : c.K ≠ c.k
  atK : mem c.V c.K = false ∧ mem c.O c.K = false
  atk : mem c.V c.k = false ∧ mem c.O c.k = false
  atX : c.x ≠ .pawn → c.X ≠ c.K ∧ c.X ≠ c.k ∧ mem c.V c.X = false ∧ mem c.O c.X = false
  atY : c.y ≠ .pawn → c.Y ≠ c.K ∧ c.Y ≠ c.k ∧ mem c.V c.Y = false ∧ mem c.O c.Y = false
  two : c.x ≠ .pawn → c.y ≠ .pawn → c.X ≠ c.Y
  atq : c.z ≠ .pawn → c.q ≠ c.K ∧ c.q ≠ c.k ∧ mem c.V c.q = false ∧ mem c.O c.q = false
  qX : c.z ≠ .pawn → c.x ≠ .pawn → c.q ≠ c.X
  qY : c.z ≠ .pawn → c.y ≠ .pawn → c.q ≠ c.Y
  pawns : ∀ s, mem c.V s = true → mem c.O s = false
  one : c.x ≠ .king ∧ c.y ≠ .king ∧ c.z ≠ .king

/-- The board shows this scene. -/
def On (c : Scene) (b : Board) : Prop := ∀ s : Square, b[s] = c.man s

/-- Without `t`. -/
@[inline] def less (a : UInt64) (t : Square) : UInt64 := a &&& ~~~single t

theorem mem_less {a : UInt64} {s t : Square} : mem (less a t) s = (mem a s && !decide (t = s)) := by simp [less]

/-- White has gone to `t`: what Black had there is gone. -/
def hit (c : Scene) (t : Square) : Scene := { c with O := less c.O t, z := if c.q = t then .pawn else c.z }
/-- Black has gone to `t`: what White had there is gone. -/
def lose (c : Scene) (t : Square) : Scene :=
  { c with V := less c.V t, x := if c.X = t then .pawn else c.x, y := if c.Y = t then .pawn else c.y }

/-! ## The scenes after a move -/

def kingW (c : Scene) (t : Square) : Scene := { c.hit t with K := t }
def manX (c : Scene) (t : Square) : Scene := { c.hit t with X := t }
def manY (c : Scene) (t : Square) : Scene := { c.hit t with Y := t }
def pawnW (c : Scene) (s t : Square) : Scene := { c.hit t with V := less c.V s ||| single t }
def newX (c : Scene) (s t : Square) (x : Kind) : Scene := { c.hit t with V := less c.V s, x := x, X := t }
def newY (c : Scene) (s t : Square) (y : Kind) : Scene := { c.hit t with V := less c.V s, y := y, Y := t }

def kingB (c : Scene) (t : Square) : Scene := { c.lose t with k := t }
def manB (c : Scene) (t : Square) : Scene := { c.lose t with q := t }
def pawnB (c : Scene) (s t : Square) : Scene := { c.lose t with O := less c.O s ||| single t }
def crown (c : Scene) (s t : Square) (z : Kind) : Scene := { c.lose t with O := less c.O s, z := z, q := t }

section
variable {c : Scene} {b : Board} {s t : Square}

/-- On `t` there is none of White's men. -/
def NotWhite (c : Scene) (t : Square) : Prop := t ≠ c.K ∧ mem c.V t = false ∧ (c.x ≠ .pawn → t ≠ c.X) ∧ (c.y ≠ .pawn → t ≠ c.Y)
/-- On `t` there is none of Black's men. -/
def NotBlack (c : Scene) (t : Square) : Prop := t ≠ c.k ∧ mem c.O t = false ∧ (c.z ≠ .pawn → t ≠ c.q)

instance : Decidable (NotWhite c t) := by unfold NotWhite; infer_instance
instance : Decidable (NotBlack c t) := by unfold NotBlack; infer_instance

/-- Opens a scene and what is known about it. -/
macro "open_scene" h:ident f:ident : tactic => `(tactic| (
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := $f
  constructor
  · intro u; have := $h u; have := h10 u; rw [get_go]; simp only [man, kingW, manX, manY, pawnW, newX, newY, kingB, manB, pawnB, crown, hit, lose, mem_less, mem_or, mem_single] at *; grind (splits := 24)
  · constructor <;> simp only [kingW, manX, manY, pawnW, newX, newY, kingB, manB, pawnB, crown, hit, lose, mem_less, mem_or, mem_single] at * <;> grind (splits := 24)))

theorem kingW_on (h : c.On b) (f : c.Fits) (hk : t ≠ c.k) (free : c.NotWhite t) : (c.kingW t).On (go b c.K t ⟨.white, .king⟩) ∧ (c.kingW t).Fits := by
  obtain ⟨a1, a2, a3, a4⟩ := free
  open_scene h f

theorem manX_on (h : c.On b) (f : c.Fits) (hx : c.x ≠ .pawn) (hk : t ≠ c.k) (free : c.NotWhite t) : (c.manX t).On (go b c.X t ⟨.white, c.x⟩) ∧ (c.manX t).Fits := by
  obtain ⟨a1, a2, a3, a4⟩ := free
  open_scene h f

theorem manY_on (h : c.On b) (f : c.Fits) (hy : c.y ≠ .pawn) (hk : t ≠ c.k) (free : c.NotWhite t) : (c.manY t).On (go b c.Y t ⟨.white, c.y⟩) ∧ (c.manY t).Fits := by
  obtain ⟨a1, a2, a3, a4⟩ := free
  open_scene h f

theorem pawnW_on (h : c.On b) (f : c.Fits) (hs : mem c.V s = true) (hk : t ≠ c.k) (free : c.NotWhite t) : (c.pawnW s t).On (go b s t ⟨.white, .pawn⟩) ∧ (c.pawnW s t).Fits := by
  obtain ⟨a1, a2, a3, a4⟩ := free
  open_scene h f

theorem newX_on {x : Kind} (h : c.On b) (f : c.Fits) (hs : mem c.V s = true) (hx : c.x = .pawn) (k1 : x ≠ .king) (k2 : x ≠ .pawn) (hk : t ≠ c.k) (free : c.NotWhite t) :
    (c.newX s t x).On (go b s t ⟨.white, x⟩) ∧ (c.newX s t x).Fits := by
  obtain ⟨a1, a2, a3, a4⟩ := free
  open_scene h f

theorem newY_on {y : Kind} (h : c.On b) (f : c.Fits) (hs : mem c.V s = true) (hy : c.y = .pawn) (k1 : y ≠ .king) (k2 : y ≠ .pawn) (hk : t ≠ c.k) (free : c.NotWhite t) :
    (c.newY s t y).On (go b s t ⟨.white, y⟩) ∧ (c.newY s t y).Fits := by
  obtain ⟨a1, a2, a3, a4⟩ := free
  open_scene h f

theorem kingB_on (h : c.On b) (f : c.Fits) (hK : t ≠ c.K) (free : c.NotBlack t) : (c.kingB t).On (go b c.k t ⟨.black, .king⟩) ∧ (c.kingB t).Fits := by
  obtain ⟨a1, a2, a3⟩ := free
  open_scene h f

theorem manB_on (h : c.On b) (f : c.Fits) (hz : c.z ≠ .pawn) (hK : t ≠ c.K) (free : c.NotBlack t) : (c.manB t).On (go b c.q t ⟨.black, c.z⟩) ∧ (c.manB t).Fits := by
  obtain ⟨a1, a2, a3⟩ := free
  open_scene h f

theorem pawnB_on (h : c.On b) (f : c.Fits) (hs : mem c.O s = true) (hK : t ≠ c.K) (free : c.NotBlack t) : (c.pawnB s t).On (go b s t (foot t)) ∧ (c.pawnB s t).Fits := by
  obtain ⟨a1, a2, a3⟩ := free
  open_scene h f

theorem crown_on {z : Kind} (h : c.On b) (f : c.Fits) (hs : mem c.O s = true) (hz : c.z = .pawn) (k1 : z ≠ .king) (k2 : z ≠ .pawn) (hK : t ≠ c.K) (free : c.NotBlack t) :
    (c.crown s t z).On (go b s t ⟨.black, z⟩) ∧ (c.crown s t z).Fits := by
  obtain ⟨a1, a2, a3⟩ := free
  open_scene h f

/-! ## What the board shows -/

theorem On.K_ (h : c.On b) : b[c.K] = some ⟨.white, .king⟩ := by rw [h c.K]; simp [man]
theorem On.k_ (h : c.On b) (f : c.Fits) : b[c.k] = some ⟨.black, .king⟩ := by rw [h c.k]; simp [man, f.kings.symm]
theorem On.X_ (h : c.On b) (f : c.Fits) (hx : c.x ≠ .pawn) : b[c.X] = some ⟨.white, c.x⟩ := by
  have := f.atX hx; rw [h c.X]; simp [man, this.1, this.2.1, hx]
theorem On.Y_ (h : c.On b) (f : c.Fits) (hy : c.y ≠ .pawn) : b[c.Y] = some ⟨.white, c.y⟩ := by
  have := f.atY hy; have := f.two; rw [h c.Y]; simp only [man]; grind
theorem On.q_ (h : c.On b) (f : c.Fits) (hq : c.z ≠ .pawn) : b[c.q] = some ⟨.black, c.z⟩ := by
  have := f.atq hq; have := f.qX hq; have := f.qY hq; rw [h c.q]; simp only [man]; grind
theorem On.V_ (h : c.On b) (f : c.Fits) (hs : mem c.V s = true) : b[s] = some ⟨.white, .pawn⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := f; rw [h s]; simp only [man]; grind
theorem On.O_ (h : c.On b) (f : c.Fits) (hs : mem c.O s = true) : b[s] = some (foot s) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := f; have := h10 s; rw [h s]; simp only [man]; grind

/-- White's men. -/
theorem On.white (h : c.On b) {m : Man} (e : b[s] = some m) (side : m.side = .white) :
    (s = c.K ∧ m = ⟨.white, .king⟩) ∨ (c.x ≠ .pawn ∧ s = c.X ∧ m = ⟨.white, c.x⟩) ∨ (c.y ≠ .pawn ∧ s = c.Y ∧ m = ⟨.white, c.y⟩) ∨ (mem c.V s = true ∧ m = ⟨.white, .pawn⟩) := by
  have := @foot_side s; rw [h s] at e; simp only [man] at e; grind (splits := 24)

/-- Black's men. -/
theorem On.black (h : c.On b) {m : Man} (e : b[s] = some m) (side : m.side = .black) :
    (s = c.k ∧ m = ⟨.black, .king⟩) ∨ (c.z ≠ .pawn ∧ s = c.q ∧ m = ⟨.black, c.z⟩) ∨ (mem c.O s = true ∧ m = foot s) := by
  rw [h s] at e; simp only [man] at e; grind (splits := 24)

theorem On.notWhite (h : c.On b) (f : c.Fits) (free : ∀ y, b[t] = some y → y.side ≠ .white) : c.NotWhite t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl; exact free _ h.K_ rfl
  · cases e : mem c.V t with | false => rfl | true => exact absurd rfl (free _ (h.V_ f e))
  · rintro hx rfl; exact free _ (h.X_ f hx) rfl
  · rintro hy rfl; exact free _ (h.Y_ f hy) rfl

theorem On.notBlack (h : c.On b) (free : c.NotBlack t) : ∀ y, b[t] = some y → y.side ≠ .black := by
  intro y e side
  obtain ⟨a1, a2, a3⟩ := free
  rcases h.black e side with ⟨e, _⟩ | ⟨hq, e, _⟩ | ⟨e, _⟩
  · exact a1 e
  · exact a3 hq e
  · rw [e] at a2; cases a2

/-! ## Check -/

/-- White's pawns attack these squares. -/
def hitsW (V : UInt64) : UInt64 := gather (fun s => hitW[s]) (squares V)
/-- Black's pawns attack these squares. -/
def hitsB (O : UInt64) : UInt64 := gather (fun s => hitB[s]) (squares O)

theorem mem_hitsW {V : UInt64} : mem (hitsW V) t = true ↔ ∃ s, mem V s = true ∧ t ∈ [((-1 : Int), (1 : Int)), (1, 1)].filterMap s.step := by simp only [hitsW, mem_gather, mem_squares, mem_hitW]
theorem mem_hitsB {O : UInt64} : mem (hitsB O) t = true ↔ ∃ s, mem O s = true ∧ t ∈ [((-1 : Int), (-1 : Int)), (1, -1)].filterMap s.step := by simp only [hitsB, mem_gather, mem_squares, mem_hitB]

/-- Black isn't in check if none of White's men attacks his king. -/
theorem On.safe (h : c.On b) (f : c.Fits) (far : mem near[c.K] c.k = false) (pawns : mem (hitsW c.V) c.k = false)
    (hx : c.x ≠ .pawn → c.k ∉ b.attacks ⟨.white, c.x⟩ c.X) (hy : c.y ≠ .pawn → c.k ∉ b.attacks ⟨.white, c.y⟩ c.Y) : b.inCheck .black = false := by
  cases e : b.inCheck .black with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨u, hu, a⟩ := inCheck_iff.1 e
    obtain ⟨s, m, hs, side, a⟩ := attacked_iff.1 a
    have uk : u = c.k := by
      rcases h.black hu rfl with ⟨e, _⟩ | ⟨_, _, e⟩ | ⟨_, e⟩
      · exact e
      · exact absurd (congrArg Man.kind e).symm f.one.2.2
      · exact absurd (congrArg Man.kind e).symm foot_king
    subst uk
    rcases h.white hs side with ⟨rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl⟩
    · rw [mem_near.2 a] at far; cases far
    · exact hx h1 a
    · exact hy h1 a
    · rw [mem_hitsW.2 ⟨s, h1, a⟩] at pawns; cases pawns

/-- White is in check if Black's man attacks his king. -/
theorem On.check_man (h : c.On b) (f : c.Fits) (hq : c.z ≠ .pawn) (a : c.K ∈ b.attacks ⟨.black, c.z⟩ c.q) : b.inCheck .white = true :=
  inCheck_iff.2 ⟨c.K, h.K_, attacked_iff.2 ⟨c.q, _, h.q_ f hq, rfl, a⟩⟩

/-- On the first rank no black pawn can move any more. -/
theorem high_step {s t : Square} {x : Int} (h : s.step (x, -1) = some t) : s.rank ≠ 0 := by have := (step_iff.1 h).2; simp only at this; omega
theorem high_hit {s t : Square} (h : t ∈ [((-1 : Int), (-1 : Int)), (1, -1)].filterMap s.step) : s.rank ≠ 0 := by
  obtain ⟨d, hd, st⟩ := List.mem_filterMap.1 h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl <;> exact high_step st

theorem On.check_pawn (h : c.On b) (f : c.Fits) (a : mem (hitsB c.O) c.K = true) : b.inCheck .white = true := by
  obtain ⟨s, hs, a⟩ := mem_hitsB.1 a
  exact inCheck_iff.2 ⟨c.K, h.K_, attacked_iff.2 ⟨s, ⟨.black, .pawn⟩, by rw [h.O_ f hs, foot_pawn (high_hit a)], rfl, a⟩⟩

/-- White is in check, too, if a queen on the first rank attacks his king. -/
theorem On.check_stay (h : c.On b) (f : c.Fits) (hs : mem c.O s = true) (r : s.rank = 0) (a : c.K ∈ b.attacks ⟨.black, .queen⟩ s) : b.inCheck .white = true :=
  inCheck_iff.2 ⟨c.K, h.K_, attacked_iff.2 ⟨s, ⟨.black, .queen⟩, by rw [h.O_ f hs, foot_queen r], rfl, a⟩⟩

theorem On.check_king (h : c.On b) (f : c.Fits) (a : mem near[c.K] c.k = true) : b.inCheck .white = true :=
  inCheck_iff.2 ⟨c.K, h.K_, attacked_iff.2 ⟨c.k, _, h.k_ f, rfl, near_symm (mem_near.1 a)⟩⟩

/-! ## All that White can do -/

/-- What a white pawn is after its move to `t`. -/
def Up (t : Square) (z : Kind) : Prop := (t.rank ≠ 7 ∧ z = .pawn) ∨ (t.rank = 7 ∧ (z = .queen ∨ z = .rook ∨ z = .bishop ∨ z = .knight))

theorem up_of_arrive {j : Option Square} {mv : Move} (hr : t.rank ≠ 0) (h : mv ∈ (⟨b, .white, j⟩ : Position).arrive s t) :
    ∃ z, mv = { start := s, goal := t, man := ⟨.white, z⟩ } ∧ Up t z := by
  simp only [Position.arrive, hr, false_or] at h
  split at h
  · rename_i e
    obtain ⟨kind, hk, rfl⟩ := List.mem_map.1 h
    exact ⟨kind, rfl, Or.inr ⟨e, by simpa using hk⟩⟩
  · rename_i e
    rw [List.mem_singleton] at h; exact ⟨.pawn, h, Or.inl ⟨e, rfl⟩⟩

/-- How a white pawn gets from `s` to `t`: one step, two steps, or it takes. -/
def Way (c : Scene) (s t : Square) : Prop :=
  (s.step (0, 1) = some t ∧ c.man t = none) ∨
  (s.rank = 1 ∧ (∃ u, s.step (0, 1) = some u ∧ c.man u = none) ∧ s.step (0, 2) = some t ∧ c.man t = none ∧ t.rank ≠ 7) ∨
  (t ∈ [((-1 : Int), (1 : Int)), (1, 1)].filterMap s.step ∧ ¬ c.NotBlack t)

theorem pawn_ways (h : c.On b) {mv : Move} (hm : mv ∈ (⟨b, .white, none⟩ : Position).pawnMoves s) :
    ∃ t z over, c.Way s t ∧ Up t z ∧ mv = { start := s, goal := t, man := ⟨.white, z⟩, over := over } ∧ (∀ u, over = some u → u.rank = 2) ∧
      (∀ u, s.step (0, 1) = some u → s.step (0, 2) = some t → over = some u) ∧ ∀ y, b[t] = some y → y.side ≠ .white := by
  have short : ∀ {t : Square} {d : Int}, s.step (d, 1) = some t → s.step (0, 2) = some t → False := fun h h' => by
    have := (step_iff.1 h).2; have := (step_iff.1 h').2; simp only at *; omega
  simp only [Position.pawnMoves, List.mem_append, Side.forward, Side.home, show (2 : Int) * 1 = 2 from rfl] at hm
  rcases hm with hm | hm
  · cases ht : s.step (0, 1) with
    | none => simp [ht] at hm
    | some t =>
      have r0 : t.rank ≠ 0 := by have := (step_iff.1 ht).2; simp only at this; omega
      simp only [ht] at hm
      by_cases free : b[t] = none
      · simp only [free, ite_true, List.mem_append] at hm
        rcases hm with hm | hm
        · obtain ⟨z, e, hz⟩ := up_of_arrive r0 hm
          exact ⟨t, z, none, Or.inl ⟨ht, by rw [← h t]; exact free⟩, hz, e, by simp, fun _ _ h' => (short ht h').elim, by simp [free]⟩
        · by_cases home : s.rank = 1
          · simp only [home, ite_true] at hm
            cases hu : s.step (0, 2) with
            | none => simp [hu] at hm
            | some u =>
              simp only [hu] at hm
              by_cases free' : b[u] = none
              · simp only [free', ite_true, List.mem_singleton] at hm
                have r7 : u.rank ≠ 7 := by have := (step_iff.1 hu).2; simp only at this; omega
                have r2 : t.rank = 2 := by have := (step_iff.1 ht).2; simp only at this; omega
                exact ⟨u, .pawn, some t, Or.inr (Or.inl ⟨home, ⟨t, ht, by rw [← h t]; exact free⟩, hu, by rw [← h u]; exact free', r7⟩), Or.inl ⟨r7, rfl⟩, hm,
                  fun v e => by cases e; exact r2, fun v h1 _ => h1, by simp [free']⟩
              · simp only [free', ite_false] at hm; cases hm
          · simp only [home, ite_false] at hm; cases hm
      · simp only [free, ite_false] at hm; cases hm
  · obtain ⟨t, ht, hm⟩ := List.mem_flatMap.1 hm
    have ht : t ∈ [((-1 : Int), (1 : Int)), (1, 1)].filterMap s.step := ht
    cases hy : b[t] with
    | none => simp [hy] at hm
    | some y =>
      simp only [hy] at hm
      by_cases own : y.side = .white
      · simp [own] at hm
      · simp only [own, ite_false] at hm
        have r0 : t.rank ≠ 0 := by
          obtain ⟨d, hd, e⟩ := List.mem_filterMap.1 ht
          have := (step_iff.1 e).2
          have : d.2 = 1 := by revert hd; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (rfl | rfl) <;> rfl
          omega
        obtain ⟨z, e, hz⟩ := up_of_arrive r0 hm
        have far : ∀ u, s.step (0, 1) = some u → s.step (0, 2) = some t → none = some u := by
          obtain ⟨⟨x, d⟩, hd, st⟩ := List.mem_filterMap.1 ht
          have : d = 1 := by revert hd; simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]; rintro (⟨_, e⟩ | ⟨_, e⟩) <;> exact e
          subst this; exact fun _ _ h' => (short st h').elim
        refine ⟨t, z, none, Or.inr (Or.inr ⟨ht, fun no => ?_⟩), hz, e, by simp, far, fun z hz => by rw [hy] at hz; cases hz; exact own⟩
        exact h.notBlack no y hy (Side.eq_other_of_ne own)

theorem tries_white {j : Option Square} {mv : Move} (hm : mv ∈ (⟨b, .white, j⟩ : Position).tries) :
    ∃ s x, b[s] = some x ∧ x.side = .white ∧ ((x.kind = .pawn ∧ mv ∈ (⟨b, .white, j⟩ : Position).pawnMoves s) ∨
      (x.kind ≠ .pawn ∧ ∃ t ∈ b.attacks x s, mv = { start := s, goal := t, man := x } ∧ ∀ y, b[t] = some y → y.side ≠ .white)) := by
  obtain ⟨s, _, hm⟩ := List.mem_flatMap.1 hm
  simp only at hm
  cases hx : b[s] with
  | none => simp [hx] at hm
  | some x =>
    simp only [hx] at hm
    by_cases side : x.side = .white
    · refine ⟨s, x, hx, side, ?_⟩
      simp only [side, ne_eq, not_true_eq_false, ite_false] at hm
      by_cases pawn : x.kind = .pawn
      · simp only [pawn, ite_true] at hm; exact Or.inl ⟨pawn, hm⟩
      · simp only [pawn, ite_false] at hm
        obtain ⟨t, ht, hm⟩ := List.mem_filterMap.1 hm
        refine Or.inr ⟨pawn, t, ht, ?_⟩
        cases hy : b[t] with
        | none => simp only [hy, Option.some.injEq] at hm; exact ⟨hm.symm, by simp⟩
        | some y =>
          simp only [hy] at hm
          by_cases own : y.side = .white
          · simp [own] at hm
          · simp only [own, ite_false, Option.some.injEq] at hm
            exact ⟨hm.symm, by rintro _ ⟨⟩; exact own⟩
    · simp [side] at hm

/-- Every legal move of White, if Black isn't in check: his king goes, one of his two men goes, or a pawn. -/
theorem white_cases (h : c.On b) (f : c.Fits) (quiet : b.inCheck .black = false) {r : Position} (hr : r ∈ (⟨b, .white, none⟩ : Position).moves) :
    r.turn = .black ∧ r.board.inCheck .white = false ∧ (∀ u, r.jumped = some u → u.rank = 2) ∧ ∃ t, c.NotWhite t ∧ t ≠ c.k ∧
      ((t ∈ around.filterMap c.K.step ∧ r.board = go b c.K t ⟨.white, .king⟩) ∨
       (c.x ≠ .pawn ∧ t ∈ b.attacks ⟨.white, c.x⟩ c.X ∧ r.board = go b c.X t ⟨.white, c.x⟩) ∨
       (c.y ≠ .pawn ∧ t ∈ b.attacks ⟨.white, c.y⟩ c.Y ∧ r.board = go b c.Y t ⟨.white, c.y⟩) ∨
       (∃ s z, mem c.V s = true ∧ c.Way s t ∧ Up t z ∧ r.board = go b s t ⟨.white, z⟩ ∧
         ∀ u, s.step (0, 1) = some u → s.step (0, 2) = some t → (∃ p, r.board[p] = some ⟨.black, .pawn⟩ ∧ u ∈ r.board.attacks ⟨.black, .pawn⟩ p) → r.jumped = some u)) := by
  obtain ⟨mv, hm, rfl, legal⟩ := moves_of hr
  obtain ⟨s, x, hs, side, g⟩ := tries_white hm
  have jump : ∀ u, ((⟨b, .white, none⟩ : Position).play mv).jumped = some u → u.rank = 2 := by
    intro u e
    have e : mv.over = some u := (Option.filter_eq_some_iff.1 e).1
    rcases g with ⟨_, g⟩ | ⟨_, t, _, rfl, _⟩
    · obtain ⟨_, _, over, _, _, rfl, r, _, _⟩ := pawn_ways h g; exact r u e
    · cases e
  refine ⟨rfl, legal, jump, ?_⟩
  have notk : ∀ {t}, t ∈ b.attacks x s → t ≠ c.k := by
    rintro t ht rfl
    rw [check_of (h.k_ f) hs side ht] at quiet; cases quiet
  have plain : x.kind ≠ .pawn → ∃ t, c.NotWhite t ∧ t ≠ c.k ∧ t ∈ b.attacks x s ∧ ((⟨b, .white, none⟩ : Position).play mv).board = go b s t x := by
    intro np
    obtain ⟨_, t, ht, rfl, free⟩ := g.resolve_left fun no => np no.1
    exact ⟨t, h.notWhite f free, notk ht, ht, rfl⟩
  rcases h.white hs side with ⟨rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl⟩
  · obtain ⟨t, a1, a2, a3, a4⟩ := plain (by decide)
    exact ⟨t, a1, a2, Or.inl ⟨a3, a4⟩⟩
  · obtain ⟨t, a1, a2, a3, a4⟩ := plain h1
    exact ⟨t, a1, a2, Or.inr (Or.inl ⟨h1, a3, a4⟩)⟩
  · obtain ⟨t, a1, a2, a3, a4⟩ := plain h1
    exact ⟨t, a1, a2, Or.inr (Or.inr (Or.inl ⟨h1, a3, a4⟩))⟩
  · obtain ⟨_, hm⟩ := g.resolve_right fun no => absurd rfl no.1
    obtain ⟨t, z, over, way, up, rfl, _, two, free⟩ := pawn_ways h hm
    refine ⟨t, h.notWhite f free, ?_, Or.inr (Or.inr (Or.inr ⟨s, z, h1, way, up, rfl, fun u h1 h2 ⟨p, hp, a⟩ => ?_⟩))⟩
    rotate_left
    · show Option.filter _ over = some u
      rw [two u h1 h2, Option.filter_some, ite_eq_left]
      exact List.any_eq_true.2 ⟨p, Square.mem_all p, by
        rw [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem]; exact ⟨hp, a⟩⟩
    rintro rfl
    rcases way with ⟨_, w⟩ | ⟨_, _, _, w, _⟩ | ⟨w, _⟩
    · rw [← h c.k, h.k_ f] at w; cases w
    · rw [← h c.k, h.k_ f] at w; cases w
    · exact notk w rfl

/-! ## What Black may do -/

theorem mem_moves {p : Position} {mv : Move} (hm : mv ∈ p.tries) (legal : (p.play mv).board.inCheck p.turn = false) : p.play mv ∈ p.moves :=
  List.mem_filterMap.2 ⟨mv, hm, by simp only [Position.result, legal, Bool.false_eq_true, ite_false]⟩

theorem piece_black {j : Option Square} {m : Man} (hs : b[s] = some m) (side : m.side = .black) (np : m.kind ≠ .pawn) (ht : t ∈ b.attacks m s) (free : ∀ y, b[t] = some y → y.side ≠ .black)
    (legal : (go b s t m).inCheck .black = false) : (⟨go b s t m, .white, none⟩ : Position) ∈ (⟨b, .black, j⟩ : Position).moves := by
  refine mem_moves (p := ⟨b, .black, j⟩) (mv := { start := s, goal := t, man := m }) ?_ legal
  refine List.mem_flatMap.2 ⟨s, Square.mem_all s, ?_⟩
  simp only [hs, side, ne_eq, not_true_eq_false, ite_false, np]
  refine List.mem_filterMap.2 ⟨t, ht, ?_⟩
  cases hy : b[t] with
  | none => rfl
  | some y => simp only [free y hy, ite_false]

theorem king_move {j : Option Square} (h : c.On b) (f : c.Fits) (ht : t ∈ around.filterMap c.k.step) (free : c.NotBlack t) (legal : (go b c.k t ⟨.black, .king⟩).inCheck .black = false) :
    (⟨go b c.k t ⟨.black, .king⟩, .white, none⟩ : Position) ∈ (⟨b, .black, j⟩ : Position).moves :=
  piece_black (h.k_ f) rfl (by decide) ht (h.notBlack free) legal

theorem man_move {j : Option Square} (h : c.On b) (f : c.Fits) (hq : c.z ≠ .pawn) (ht : t ∈ b.attacks ⟨.black, c.z⟩ c.q) (free : c.NotBlack t) (legal : (go b c.q t ⟨.black, c.z⟩).inCheck .black = false) :
    (⟨go b c.q t ⟨.black, c.z⟩, .white, none⟩ : Position) ∈ (⟨b, .black, j⟩ : Position).moves :=
  piece_black (h.q_ f hq) rfl hq ht (h.notBlack free) legal

theorem pawn_black {j : Option Square} {mv : Move} (h : c.On b) (f : c.Fits) (hs : mem c.O s = true) (r : s.rank ≠ 0) (hm : mv ∈ (⟨b, .black, j⟩ : Position).pawnMoves s) : mv ∈ (⟨b, .black, j⟩ : Position).tries := by
  refine List.mem_flatMap.2 ⟨s, Square.mem_all s, ?_⟩
  simp only [h.O_ f hs, foot_pawn r, ne_eq, not_true_eq_false, ite_false, ite_true]; exact hm

/-- What a black pawn may be after its move to `t`: we only need queens and knights. -/
def Down (t : Square) (z : Kind) : Prop := (t.rank ≠ 0 ∧ t.rank ≠ 7 ∧ z = .pawn) ∨ (t.rank = 0 ∧ (z = .queen ∨ z = .knight))

theorem arrive_down {j : Option Square} {z : Kind} (hz : Down t z) : ({ start := s, goal := t, man := ⟨.black, z⟩ } : Move) ∈ (⟨b, .black, j⟩ : Position).arrive s t := by
  unfold Position.arrive
  rcases hz with ⟨h0, h7, rfl⟩ | ⟨h0, rfl | rfl⟩
  · rw [ite_eq_right (by omega)]; simp
  · rw [ite_eq_left (Or.inl h0)]; simp
  · rw [ite_eq_left (Or.inl h0)]; simp

/-- What `foot` says fits that. -/
theorem down_foot (h : t.rank ≠ 7) : Down t (foot t).kind := by
  by_cases r : t.rank = 0
  · rw [foot_queen r]; exact Or.inr ⟨r, Or.inl rfl⟩
  · rw [foot_pawn r]; exact Or.inl ⟨r, h, rfl⟩

/-- A pawn steps ahead. -/
theorem pawn_step {j : Option Square} {z : Kind} (h : c.On b) (f : c.Fits) (hs : mem c.O s = true) (ht : s.step (0, -1) = some t) (free : c.man t = none) (hz : Down t z)
    (legal : (go b s t ⟨.black, z⟩).inCheck .black = false) : (⟨go b s t ⟨.black, z⟩, .white, none⟩ : Position) ∈ (⟨b, .black, j⟩ : Position).moves := by
  refine mem_moves (p := ⟨b, .black, j⟩) (mv := { start := s, goal := t, man := ⟨.black, z⟩ }) (pawn_black h f hs (high_step ht) ?_) legal
  have free : b[t] = none := by rw [h t]; exact free
  simp only [Position.pawnMoves, List.mem_append, Side.forward, ht, free, ite_true]
  exact Or.inl (Or.inl (arrive_down hz))

/-- A pawn steps two squares ahead, and none of White's could take it in passing. -/
theorem pawn_double {j : Option Square} {u : Square} (h : c.On b) (f : c.Fits) (hs : mem c.O s = true) (home : s.rank = 6) (hu : s.step (0, -1) = some u) (free : c.man u = none)
    (ht : s.step (0, -2) = some t) (free' : c.man t = none) (safe : mem (hitsW c.V) u = false)
    (legal : (go b s t ⟨.black, .pawn⟩).inCheck .black = false) : (⟨go b s t ⟨.black, .pawn⟩, .white, none⟩ : Position) ∈ (⟨b, .black, j⟩ : Position).moves := by
  have free : b[u] = none := by rw [h u]; exact free
  have free' : b[t] = none := by rw [h t]; exact free'
  have play : (⟨b, .black, j⟩ : Position).play { start := s, goal := t, man := ⟨.black, .pawn⟩, over := some u } = ⟨go b s t ⟨.black, .pawn⟩, .white, none⟩ := by
    show (⟨go b s t ⟨.black, .pawn⟩, .white, _⟩ : Position) = _
    congr 1
    show Option.filter _ (some u) = none
    rw [Option.filter_some, ite_eq_right]
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, not_exists, not_and]
    intro v _ hv a
    change (go b s t ⟨.black, .pawn⟩)[v] = some ⟨.white, .pawn⟩ at hv
    have hv : b[v] = some ⟨.white, .pawn⟩ := by
      rw [get_go] at hv; split at hv
      · cases hv
      · split at hv
        · cases hv
        · exact hv
    have mv : mem c.V v = true := by
      rcases h.white hv rfl with ⟨_, e⟩ | ⟨n, _, e⟩ | ⟨n, _, e⟩ | ⟨e, _⟩
      · cases e
      · simp only [Man.mk.injEq, true_and] at e; exact absurd e.symm n
      · simp only [Man.mk.injEq, true_and] at e; exact absurd e.symm n
      · exact e
    rw [mem_hitsW.2 ⟨v, mv, a⟩] at safe; cases safe
  have legal' : ((⟨b, .black, j⟩ : Position).play { start := s, goal := t, man := ⟨.black, .pawn⟩, over := some u }).board.inCheck .black = false := by rw [play]; exact legal
  rw [← play]
  refine mem_moves (p := ⟨b, .black, j⟩) (pawn_black h f hs (by omega) ?_) legal'
  simp only [Position.pawnMoves, List.mem_append, Side.forward, Side.home, show (2 : Int) * -1 = -2 from rfl, hu, free, ite_true, home, ht, free']
  exact Or.inl (Or.inr (by simp))

/-- White's pawn has just gone over `t` to `v`, and a black pawn on `s` takes it in passing. -/
theorem pawn_pass {v : Square} (h : c.On b) (f : c.Fits) (hs : mem c.O s = true) (r : t.rank ≠ 0) (ht : t ∈ [((-1 : Int), (-1 : Int)), (1, -1)].filterMap s.step) (free : c.man t = none)
    (hv : t.step (0, 1) = some v) (foe : mem c.V v = true) :
    ({ c with V := less c.V v, O := less c.O s ||| single t } : Scene).On (go (b.set s none) v t ⟨.black, .pawn⟩) ∧ ({ c with V := less c.V v, O := less c.O s ||| single t } : Scene).Fits ∧
    ((go (b.set s none) v t ⟨.black, .pawn⟩).inCheck .black = false → (⟨go (b.set s none) v t ⟨.black, .pawn⟩, .white, none⟩ : Position) ∈ (⟨b, .black, some t⟩ : Position).moves) := by
  have hb : b[t] = none := by rw [h t]; exact free
  have on' : ({ c with V := less c.V v, O := less c.O s ||| single t } : Scene).On (go (b.set s none) v t ⟨.black, .pawn⟩) := by
    rw [← foot_pawn r]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := f
    intro u; have := h u; have := h10 u; rw [get_go, get_setS]; simp only [man, mem_less, mem_or, mem_single] at *; grind (splits := 24)
  have f' : ({ c with V := less c.V v, O := less c.O s ||| single t } : Scene).Fits := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := f
    constructor <;> simp only [man, mem_less, mem_or, mem_single] at * <;> grind (splits := 24)
  refine ⟨on', f', fun legal => ?_⟩
  refine mem_moves (p := ⟨b, .black, some t⟩) (mv := { start := s, goal := t, man := ⟨.black, .pawn⟩, passed := some v }) (pawn_black h f hs (high_hit ht) ?_) legal
  simp only [Position.pawnMoves, List.mem_append]
  right; refine List.mem_flatMap.2 ⟨t, ht, ?_⟩
  simp only [hb, ite_true, Side.forward, show -(-1 : Int) = 1 from rfl, hv, List.mem_singleton]

/-- A pawn takes. -/
theorem pawn_takes {j : Option Square} {z : Kind} (h : c.On b) (f : c.Fits) (hs : mem c.O s = true) (ht : t ∈ [((-1 : Int), (-1 : Int)), (1, -1)].filterMap s.step) (foe : ∃ y, b[t] = some y ∧ y.side = .white) (hz : Down t z)
    (legal : (go b s t ⟨.black, z⟩).inCheck .black = false) : (⟨go b s t ⟨.black, z⟩, .white, none⟩ : Position) ∈ (⟨b, .black, j⟩ : Position).moves := by
  refine mem_moves (p := ⟨b, .black, j⟩) (mv := { start := s, goal := t, man := ⟨.black, z⟩ }) (pawn_black h f hs (high_hit ht) ?_) legal
  obtain ⟨y, hy, side⟩ := foe
  simp only [Position.pawnMoves, List.mem_append]
  right; refine List.mem_flatMap.2 ⟨t, ht, ?_⟩
  have no : ¬ y.side = .black := by rw [side]; decide
  simp only [hy, no, ite_false]; exact arrive_down hz

end

end Scene

end Solve
