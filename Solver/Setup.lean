import Solver.Clock
import Solver.Words

/-!
# Kings, pawns and one more man

What the solver deals with: White has his king, pawns, knights that stand still, and one more man, a knight or a queen,
who moves. Black has his king and pawns.
-/

namespace Solve

/-- What stands still while the kings and White's third man move. -/
structure Men where
  /-- White's pawns -/
  W : UInt64
  /-- Black's pawns -/
  B : UInt64
  /-- White's knights that stand still -/
  S : UInt64 := 0
  /-- Is White's third man a queen? Otherwise he is a knight. -/
  queen : Bool := false
  deriving DecidableEq, Hashable, Inhabited, Repr

namespace Men

def occ (m : Men) : UInt64 := m.W ||| m.B ||| m.S
def third (m : Men) : Man := ⟨.white, if m.queen then .queen else .knight⟩

/-- Who stands on `s`, if White's king is on `K`, Black's on `k` and the third man on `X`. If `X = K`, there is no third man (any more). -/
def man (m : Men) (K k X s : Square) : Option Man :=
  if s = K then some ⟨.white, .king⟩
  else if s = k then some ⟨.black, .king⟩
  else if mem m.W s then some ⟨.white, .pawn⟩
  else if mem m.B s then some ⟨.black, .pawn⟩
  else if mem m.S s then some ⟨.white, .knight⟩
  else if s = X then some m.third
  else none

def board (m : Men) (K k X : Square) : Board := Vector.ofFn (m.man K k X)
def pos (m : Men) (K k X : Square) (turn : Side) : Position := ⟨m.board K k X, turn, none⟩

@[simp] theorem get_board (m : Men) (K k X s : Square) : (m.board K k X)[s] = m.man K k X s := by simp [board]

/-- A man is taken away from `t`. -/
def without (m : Men) (t : Square) : Men := { m with W := m.W &&& ~~~single t, B := m.B &&& ~~~single t, S := m.S &&& ~~~single t }
def moveW (m : Men) (s t : Square) : Men := { m with W := (m.W &&& ~~~single s) ||| single t }
def moveB (m : Men) (s t : Square) : Men := { m with B := (m.B &&& ~~~single s) ||| single t }

/-- No two men on one square. -/
def Apart (m : Men) : Prop := ∀ s, ¬(mem m.W s = true ∧ mem m.B s = true) ∧ ¬(mem m.W s = true ∧ mem m.S s = true) ∧ ¬(mem m.B s = true ∧ mem m.S s = true)

/-- The kings and the third man have squares of their own, and the kings don't stand next to each other. -/
structure Fits (m : Men) (K k X : Square) : Prop where
  kings : K ≠ k
  far : k ∉ around.filterMap K.step
  freeK : mem m.occ K = false
  freek : mem m.occ k = false
  freeX : mem m.occ X = false
  other : X ≠ k

end Men

/-! ## Steps -/

theorem step_iff {s t : Square} {d : Int × Int} : s.step d = some t ↔ (t.file : Int) = s.file + d.1 ∧ (t.rank : Int) = s.rank + d.2 := by
  have hf : t.file < 8 := Nat.mod_lt _ (by decide)
  have hr : t.rank < 8 := by simp only [Square.rank]; omega
  have ht : t.val = 8 * t.rank + t.file := by simp only [Square.rank, Square.file]; omega
  simp only [Square.step]
  split
  · rename_i h
    rw [Option.some.injEq, Fin.ext_iff]
    show (8 * ((s.rank : Int) + d.2) + (s.file + d.1)).toNat = t.val ↔ _
    constructor <;> intro e <;> omega
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    intro e; apply h; omega

theorem step_back {s t : Square} {x y : Int} (h : s.step (x, y) = some t) : t.step (-x, -y) = some s := by
  rw [step_iff] at *; simp only at *; omega

/-- A list of steps that has with every step the one back. -/
theorem steps_symm {l : List (Int × Int)} (e : ∀ d ∈ l, (-d.1, -d.2) ∈ l) {s t : Square} (h : t ∈ l.filterMap s.step) : s ∈ l.filterMap t.step := by
  obtain ⟨⟨x, y⟩, hd, hs⟩ := List.mem_filterMap.1 h
  exact List.mem_filterMap.2 ⟨_, e _ hd, step_back hs⟩

theorem near_symm {s t : Square} (h : t ∈ around.filterMap s.step) : s ∈ around.filterMap t.step := steps_symm (by decide) h
theorem leap_symm {s t : Square} (h : t ∈ leaps.filterMap s.step) : s ∈ leaps.filterMap t.step := steps_symm (by decide) h

theorem near_ne {s t : Square} (h : t ∈ around.filterMap s.step) : t ≠ s := by
  obtain ⟨⟨x, y⟩, hd, hs⟩ := List.mem_filterMap.1 h
  rw [step_iff] at hs; rintro rfl
  simp only [around, straight, diagonal, List.cons_append, List.nil_append, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hd
  simp only at hs; omega

/-! ## The squares a man reaches from an empty square -/

def nbrs : Vector (List Square) 64 := Vector.ofFn fun (s : Square) => around.filterMap s.step
def near : Vector UInt64 64 := Vector.ofFn fun (s : Square) => collect fun t => (around.filterMap s.step).contains t
def leap : Vector UInt64 64 := Vector.ofFn fun (s : Square) => collect fun t => (leaps.filterMap s.step).contains t
def hitW : Vector UInt64 64 := Vector.ofFn fun (s : Square) => collect fun t => ([((-1 : Int), (1 : Int)), (1, 1)].filterMap s.step).contains t
def hitB : Vector UInt64 64 := Vector.ofFn fun (s : Square) => collect fun t => ([((-1 : Int), (-1 : Int)), (1, -1)].filterMap s.step).contains t

@[simp] theorem get_nbrs (s : Square) : nbrs[s] = around.filterMap s.step := by simp [nbrs]
theorem mem_near {s t : Square} : mem near[s] t = true ↔ t ∈ around.filterMap s.step := by simp only [near, Fin.getElem_fin, Vector.getElem_ofFn, mem_collect, List.contains_iff_mem]
theorem mem_leap {s t : Square} : mem leap[s] t = true ↔ t ∈ leaps.filterMap s.step := by simp only [leap, Fin.getElem_fin, Vector.getElem_ofFn, mem_collect, List.contains_iff_mem]
theorem mem_hitW {s t : Square} : mem hitW[s] t = true ↔ t ∈ [((-1 : Int), (1 : Int)), (1, 1)].filterMap s.step := by simp only [hitW, Fin.getElem_fin, Vector.getElem_ofFn, mem_collect, List.contains_iff_mem]
theorem mem_hitB {s t : Square} : mem hitB[s] t = true ↔ t ∈ [((-1 : Int), (-1 : Int)), (1, -1)].filterMap s.step := by simp only [hitB, Fin.getElem_fin, Vector.getElem_ofFn, mem_collect, List.contains_iff_mem]

/-- The squares from `s` on in direction `d`, on an empty board. -/
def path (d : Int × Int) : Nat → Square → List Square
  | 0, _ => []
  | n + 1, s => match s.step d with
    | none => []
    | some t => t :: path d n t

def paths : Vector (List (List Square)) 64 := Vector.ofFn fun (s : Square) => around.map fun d => path d 7 s
@[simp] theorem get_paths (s : Square) : paths[s] = around.map fun d => path d 7 s := by simp [paths]

/-- Along a path up to the first square of `occ`, without that one. -/
def walk (occ : UInt64) : List Square → UInt64
  | [] => 0
  | t :: l => if mem occ t then 0 else single t ||| walk occ l

/-- All men of a set slide in one direction (`sh` is one step), as long as the squares are in `p`: seven steps at most. -/
@[inline] def slide (sh : UInt64 → UInt64) (p g : UInt64) : UInt64 :=
  let a := sh g &&& p; let b := sh a &&& p; let c := sh b &&& p; let d := sh c &&& p; let e := sh d &&& p; let f := sh e &&& p; let h := sh f &&& p
  a ||| (b ||| (c ||| (d ||| (e ||| (f ||| h)))))

/-- The squares that queens on `g` reach, if they can only stand on `p`. -/
def slides (p g : UInt64) : UInt64 :=
  let r := p &&& 0xFEFEFEFEFEFEFEFE; let l := p &&& 0x7F7F7F7F7F7F7F7F
  slide (· <<< 8) p g ||| slide (· >>> 8) p g ||| slide (· <<< 1) r g ||| slide (· >>> 1) l g |||
  slide (· <<< 9) r g ||| slide (· >>> 7) r g ||| slide (· <<< 7) l g ||| slide (· >>> 9) l g

/-- The squares from which a queen reaches `t`, if nothing stands outside `occ`. -/
@[inline] def rays (occ : UInt64) (t : Square) : UInt64 := slides (~~~occ) (single t)
/-- The squares on a line with `t`. -/
def lines : Vector UInt64 64 := Vector.ofFn fun (t : Square) => gather (gather single) paths[t]

theorem line_snoc {b : Board} {d : Int × Int} {u t : Square} (free : b[u] = none) (st : u.step d = some t) :
    ∀ {n s}, u ∈ b.line d n s → t ∈ b.line d (n + 1) s
  | 0, s, h => by simp [Board.line] at h
  | n + 1, s, h => by
    rw [Board.line] at h ⊢
    cases e : s.step d with
    | none => simp [e] at h
    | some v =>
      simp only [e, List.mem_cons] at h ⊢
      rcases h with rfl | h
      · right; rw [ite_eq_left free, Board.line, st]; simp
      · split at h
        · rename_i hv; right; rw [ite_eq_left hv]; exact line_snoc free st h
        · cases h

theorem line_of_walk {b : Board} {occ : UInt64} {x y : Int} {X : Square} (free : ∀ u, mem occ u = false → u ≠ X → b[u] = none) :
    ∀ {n t}, mem (walk occ (path (x, y) n t)) X = true → t ∈ b.line (-x, -y) n X
  | 0, t, h => by simp [path, walk] at h
  | n + 1, t, h => by
    rw [path] at h
    cases e : t.step (x, y) with
    | none => simp [e, walk] at h
    | some v =>
      simp only [e, walk] at h
      by_cases hv : mem occ v = true
      · simp [hv] at h
      · simp only [hv, Bool.false_eq_true, ite_false, mem_or, mem_single, Bool.or_eq_true, decide_eq_true_eq] at h
        by_cases ev : v = X
        · subst ev; rw [Board.line, step_back e]; simp
        · exact line_snoc (free v (by simpa using hv) ev) (step_back e) (line_of_walk free (h.resolve_left ev))

/-- Seven steps, one after the other. -/
def flood (sh : UInt64 → UInt64) (p : UInt64) : Nat → UInt64 → UInt64
  | 0, _ => 0
  | n + 1, g => (sh g &&& p) ||| flood sh p n (sh g &&& p)

theorem flood_walk {sh : UInt64 → UInt64} {p occ : UInt64} {d : Int × Int} (h : ∀ g X, mem (sh g &&& p) X = true → mem occ X = false ∧ ∃ Y, mem g Y = true ∧ Y.step d = some X) {X : Square} :
    ∀ n g, mem (flood sh p n g) X = true → ∃ Y, mem g Y = true ∧ mem (walk occ (path d n Y)) X = true
  | 0, g, hX => by simp [flood] at hX
  | n + 1, g, hX => by
    rw [flood, mem_or, Bool.or_eq_true] at hX
    rcases hX with hX | hX
    · obtain ⟨free, Y, hY, e⟩ := h g X hX
      exact ⟨Y, hY, by rw [path, e]; simp [walk, free]⟩
    · obtain ⟨Z, hZ, hX⟩ := flood_walk h n _ hX
      obtain ⟨free, Y, hY, e⟩ := h g Z hZ
      exact ⟨Y, hY, by rw [path, e]; simp [walk, free, hX]⟩

theorem slide_walk {sh : UInt64 → UInt64} {p occ g : UInt64} {d : Int × Int} (h : ∀ g X, mem (sh g &&& p) X = true → mem occ X = false ∧ ∃ Y, mem g Y = true ∧ Y.step d = some X) {X : Square}
    (hX : mem (slide sh p g) X = true) : ∃ Y, mem g Y = true ∧ mem (walk occ (path d 7 Y)) X = true := by
  refine flood_walk h 7 g ?_
  simp only [slide, mem_or, Bool.or_eq_true] at hX
  simp only [flood, mem_or, mem_zero, Bool.or_false, Bool.or_eq_true]; exact hX

theorem mem_right {s : Square} (h : mem 0xFEFEFEFEFEFEFEFE s = true) : 1 ≤ s.file := by revert s; decide
theorem mem_left {s : Square} (h : mem 0x7F7F7F7F7F7F7F7F s = true) : s.file ≤ 6 := by revert s; decide

theorem slides_walk {occ g : UInt64} {X : Square} (h : mem (slides (~~~occ) g) X = true) : ∃ Y, mem g Y = true ∧ ∃ d ∈ around, mem (walk occ (path d 7 Y)) X = true := by
  have key : ∀ {sh : UInt64 → UInt64} {p : UInt64} (d : Int × Int), d ∈ around → (∀ g X, mem (sh g &&& p) X = true → mem occ X = false ∧ ∃ Y, mem g Y = true ∧ Y.step d = some X) →
      mem (slide sh p g) X = true → ∃ Y, mem g Y = true ∧ ∃ d ∈ around, mem (walk occ (path d 7 Y)) X = true := by
    intro sh p d hd hs h
    obtain ⟨Y, hY, w⟩ := slide_walk hs h
    exact ⟨Y, hY, d, hd, w⟩
  simp only [slides, mem_or, Bool.or_eq_true] at h
  rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h
  · refine key (0, 1) (by decide) (fun g X hX => ?_) h
    simp only [mem_and, mem_not, Bool.and_eq_true, Bool.not_eq_true'] at hX
    obtain ⟨Y, e, hY⟩ := mem_shiftLeft (by decide) hX.1
    exact ⟨hX.2, Y, hY, step_iff.2 (by have : (8 : UInt64).toNat = 8 := rfl; simp only [Square.file, Square.rank]; omega)⟩
  · refine key (0, -1) (by decide) (fun g X hX => ?_) h
    simp only [mem_and, mem_not, Bool.and_eq_true, Bool.not_eq_true'] at hX
    obtain ⟨Y, e, hY⟩ := mem_shiftRight (by decide) hX.1
    exact ⟨hX.2, Y, hY, step_iff.2 (by have : (8 : UInt64).toNat = 8 := rfl; simp only [Square.file, Square.rank]; omega)⟩
  · refine key (1, 0) (by decide) (fun g X hX => ?_) h
    simp only [mem_and, mem_not, Bool.and_eq_true, Bool.not_eq_true'] at hX
    obtain ⟨Y, e, hY⟩ := mem_shiftLeft (by decide) hX.1; have := mem_right hX.2.2
    exact ⟨hX.2.1, Y, hY, step_iff.2 (by have : (1 : UInt64).toNat = 1 := rfl; simp only [Square.file, Square.rank] at *; omega)⟩
  · refine key (-1, 0) (by decide) (fun g X hX => ?_) h
    simp only [mem_and, mem_not, Bool.and_eq_true, Bool.not_eq_true'] at hX
    obtain ⟨Y, e, hY⟩ := mem_shiftRight (by decide) hX.1; have := mem_left hX.2.2
    exact ⟨hX.2.1, Y, hY, step_iff.2 (by have : (1 : UInt64).toNat = 1 := rfl; simp only [Square.file, Square.rank] at *; omega)⟩
  · refine key (1, 1) (by decide) (fun g X hX => ?_) h
    simp only [mem_and, mem_not, Bool.and_eq_true, Bool.not_eq_true'] at hX
    obtain ⟨Y, e, hY⟩ := mem_shiftLeft (by decide) hX.1; have := mem_right hX.2.2
    exact ⟨hX.2.1, Y, hY, step_iff.2 (by have : (9 : UInt64).toNat = 9 := rfl; simp only [Square.file, Square.rank] at *; omega)⟩
  · refine key (1, -1) (by decide) (fun g X hX => ?_) h
    simp only [mem_and, mem_not, Bool.and_eq_true, Bool.not_eq_true'] at hX
    obtain ⟨Y, e, hY⟩ := mem_shiftRight (by decide) hX.1; have := mem_right hX.2.2
    exact ⟨hX.2.1, Y, hY, step_iff.2 (by have : (7 : UInt64).toNat = 7 := rfl; simp only [Square.file, Square.rank] at *; omega)⟩
  · refine key (-1, 1) (by decide) (fun g X hX => ?_) h
    simp only [mem_and, mem_not, Bool.and_eq_true, Bool.not_eq_true'] at hX
    obtain ⟨Y, e, hY⟩ := mem_shiftLeft (by decide) hX.1; have := mem_left hX.2.2
    exact ⟨hX.2.1, Y, hY, step_iff.2 (by have : (7 : UInt64).toNat = 7 := rfl; simp only [Square.file, Square.rank] at *; omega)⟩
  · refine key (-1, -1) (by decide) (fun g X hX => ?_) h
    simp only [mem_and, mem_not, Bool.and_eq_true, Bool.not_eq_true'] at hX
    obtain ⟨Y, e, hY⟩ := mem_shiftRight (by decide) hX.1; have := mem_left hX.2.2
    exact ⟨hX.2.1, Y, hY, step_iff.2 (by have : (9 : UInt64).toNat = 9 := rfl; simp only [Square.file, Square.rank] at *; omega)⟩

theorem walk_not_occ {occ : UInt64} {X : Square} : ∀ {l}, mem (walk occ l) X = true → mem occ X = false
  | [], h => by simp [walk] at h
  | a :: l, h => by
    rw [walk] at h
    by_cases ha : mem occ a = true
    · simp [ha] at h
    · simp only [ha, Bool.false_eq_true, ite_false, mem_or, mem_single, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with rfl | h
      · simpa using ha
      · exact walk_not_occ h

/-- If queens slide from `g` to `X`, a queen on `X` attacks one of the squares of `g`. -/
theorem slides_attacks {b : Board} {occ g : UInt64} {X : Square} (free : ∀ u, mem occ u = false → u ≠ X → b[u] = none) (h : mem (slides (~~~occ) g) X = true) :
    ∃ Y, mem g Y = true ∧ Y ∈ b.attacks ⟨.white, .queen⟩ X := by
  obtain ⟨Y, hY, ⟨x, y⟩, hd, h⟩ := slides_walk h
  exact ⟨Y, hY, List.mem_flatMap.2 ⟨(-x, -y), (by decide : ∀ d ∈ around, (-d.1, -d.2) ∈ around) _ hd, line_of_walk free h⟩⟩

theorem slides_not_occ {occ g : UInt64} {X : Square} (h : mem (slides (~~~occ) g) X = true) : mem occ X = false := by
  obtain ⟨_, _, _, _, h⟩ := slides_walk h; exact walk_not_occ h

theorem rays_attacks {b : Board} {occ : UInt64} {X t : Square} (free : ∀ u, mem occ u = false → u ≠ X → b[u] = none) (h : mem (rays occ t) X = true) :
    t ∈ b.attacks ⟨.white, .queen⟩ X := by
  obtain ⟨Y, hY, h⟩ := slides_attacks free h
  rw [mem_single, decide_eq_true_eq] at hY; rw [hY]; exact h

theorem path_snoc {d : Int × Int} {u t : Square} (st : u.step d = some t) : ∀ {n s}, u ∈ path d n s → t ∈ path d (n + 1) s
  | 0, s, h => by simp [path] at h
  | n + 1, s, h => by
    rw [path] at h ⊢
    cases e : s.step d with
    | none => simp [e] at h
    | some v =>
      simp only [e, List.mem_cons] at h ⊢
      rcases h with rfl | h
      · right; rw [path, st]; simp
      · right; exact path_snoc st h

theorem path_of_line {b : Board} {x y : Int} {t : Square} : ∀ {n X}, t ∈ b.line (x, y) n X → X ∈ path (-x, -y) n t
  | 0, X, h => by simp [Board.line] at h
  | n + 1, X, h => by
    rw [Board.line] at h
    cases e : X.step (x, y) with
    | none => simp [e] at h
    | some v =>
      simp only [e, List.mem_cons] at h
      rcases h with rfl | h
      · rw [path, step_back e]; simp
      · split at h
        · exact path_snoc (step_back e) (path_of_line h)
        · cases h

theorem lines_of_attacks {b : Board} {c : Side} {X t : Square} (h : t ∈ b.attacks ⟨c, .queen⟩ X) : mem lines[t] X = true := by
  obtain ⟨⟨x, y⟩, hd, h⟩ := List.mem_flatMap.1 h
  simp only [lines, Fin.getElem_fin, Vector.getElem_ofFn, mem_gather, mem_single, decide_eq_true_eq]
  refine ⟨path (-x, -y) 7 t, ?_, X, path_of_line h, rfl⟩
  show _ ∈ paths[t]
  rw [get_paths]
  exact List.mem_map.2 ⟨(-x, -y), (by decide : ∀ d ∈ around, (-d.1, -d.2) ∈ around) _ hd, rfl⟩

end Solve
