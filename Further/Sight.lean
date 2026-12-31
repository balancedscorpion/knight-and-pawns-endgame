import Solver.Program
import Further.Quick

/-!
# Who sees whom

* `rides`: where a man can go, each square with the squares on the way there. `rides_of_attacks`: nothing is missing.
* `slides` finds the squares from which a queen sees a set. `slides_of_attacks`: nothing is missing there, either.
-/

namespace Solve

/-- Two words are the same if they have the same squares. -/
theorem word_ext {a b : UInt64} (h : ∀ s : Square, mem a s = mem b s) : a = b := by
  apply UInt64.toNat_inj.1; apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < 64
  · have := h ⟨i, hi⟩; rwa [mem_testBit, mem_testBit] at this
  · have big : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.toNat_lt big), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.toNat_lt big)]

/-- Along a path up to the first man of `occ`: each square, with the squares before it. -/
def ride (occ : UInt64) : List Square → UInt64 → List (Square × UInt64)
  | [], _ => []
  | t :: l, seen => (t, seen) :: (if mem occ t then [] else ride occ l (seen ||| single t))

/-- In which directions a queen, a rook or a bishop goes. -/
def dirs : Kind → List (Int × Int)
  | .queen => around
  | .rook => straight
  | .bishop => diagonal
  | _ => []

/-- Where a man goes from `s` if nothing stands outside `occ`: each square with the squares on the way. -/
def rides (x : Kind) (occ : UInt64) (s : Square) : List (Square × UInt64) :=
  if x = .knight then (leaps.filterMap s.step).map fun t => (t, 0) else (dirs x).flatMap fun d => ride occ (path d 7 s) 0

/-- The same, with the knight's jumps and the paths of the others written down once and for all. -/
def jumpsOf : Vector (List (Square × UInt64)) 64 := Vector.ofFn fun (s : Square) => (leaps.filterMap s.step).map fun t => (t, 0)
def pathsQ : Vector (List (List Square)) 64 := Vector.ofFn fun (s : Square) => around.map fun d => path d 7 s
def pathsR : Vector (List (List Square)) 64 := Vector.ofFn fun (s : Square) => straight.map fun d => path d 7 s
def pathsB : Vector (List (List Square)) 64 := Vector.ofFn fun (s : Square) => diagonal.map fun d => path d 7 s
def ridesQuick (x : Kind) (occ : UInt64) (s : Square) : List (Square × UInt64) := match x with
  | .knight => jumpsOf[s]
  | .queen => pathsQ[s].flatMap fun l => ride occ l 0
  | .rook => pathsR[s].flatMap fun l => ride occ l 0
  | .bishop => pathsB[s].flatMap fun l => ride occ l 0
  | _ => []

@[csimp] theorem rides_quick : @rides = @ridesQuick := by
  funext x occ s
  cases x <;> simp [rides, ridesQuick, jumpsOf, pathsQ, pathsR, pathsB, dirs, List.flatMap_map]

theorem ride_of_line {b : Board} {occ : UInt64} {d : Int × Int} (full : ∀ u, mem occ u = true → b[u] ≠ none) {t : Square} :
    ∀ {n s seen}, t ∈ b.line d n s → ∃ w, (t, w) ∈ ride occ (path d n s) seen ∧ ∀ u, mem w u = true → mem seen u = true ∨ b[u] = none
  | 0, s, seen, h => by simp [Board.line] at h
  | n + 1, s, seen, h => by
    rw [Board.line] at h; rw [path]
    cases e : s.step d with
    | none => simp [e] at h
    | some v =>
      simp only [e, List.mem_cons] at h ⊢
      rcases h with rfl | h
      · exact ⟨seen, by simp [ride], fun u hu => Or.inl hu⟩
      · split at h
        · rename_i free
          obtain ⟨w, hw, all⟩ := ride_of_line full (seen := seen ||| single v) h
          refine ⟨w, ?_, fun u hu => ?_⟩
          · have : mem occ v = false := by cases o : mem occ v with | false => rfl | true => exact absurd free (full v o)
            simp only [ride, this, Bool.false_eq_true, ite_false, List.mem_cons]; exact Or.inr hw
          · rcases all u hu with a | a
            · simp only [mem_or, mem_single, Bool.or_eq_true, decide_eq_true_eq] at a
              rcases a with a | rfl
              · exact Or.inl a
              · exact Or.inr free
            · exact Or.inr a
        · cases h

/-- A queen, a rook, a bishop or a knight on `s` that attacks `t`: `rides` has `t`, and nothing stands on the way. -/
theorem rides_of_attacks {b : Board} {occ : UInt64} {c : Side} {x : Kind} {s t : Square} (full : ∀ u, mem occ u = true → b[u] ≠ none) (h1 : x ≠ .pawn) (h2 : x ≠ .king)
    (h : t ∈ b.attacks ⟨c, x⟩ s) : ∃ w, (t, w) ∈ rides x occ s ∧ ∀ u, mem w u = true → b[u] = none := by
  have line : ∀ d ∈ dirs x, t ∈ b.line d 7 s → x ≠ .knight → ∃ w, (t, w) ∈ rides x occ s ∧ ∀ u, mem w u = true → b[u] = none := by
    intro d hd hl hx
    obtain ⟨w, hw, all⟩ := ride_of_line full (seen := 0) hl
    refine ⟨w, ?_, fun u hu => (all u hu).resolve_left (by simp)⟩
    simp only [rides, hx, ite_false]; exact List.mem_flatMap.2 ⟨d, hd, hw⟩
  cases x with
  | pawn => exact absurd rfl h1
  | king => exact absurd rfl h2
  | knight => exact ⟨0, by simp only [rides, ite_true]; exact List.mem_map.2 ⟨t, h, rfl⟩, by simp⟩
  | queen => obtain ⟨d, hd, hl⟩ := List.mem_flatMap.1 h; exact line d hd hl (by decide)
  | rook => obtain ⟨d, hd, hl⟩ := List.mem_flatMap.1 h; exact line d hd hl (by decide)
  | bishop => obtain ⟨d, hd, hl⟩ := List.mem_flatMap.1 h; exact line d hd hl (by decide)

theorem ride_seen {occ : UInt64} {t : Square} {w : UInt64} : ∀ {l : List Square} {seen}, (t, w) ∈ ride occ l seen → ∀ u, mem seen u = true → mem w u = true
  | [], _, h => by simp [ride] at h
  | v :: l, seen, h => fun u hu => by
    simp only [ride, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩ | h
    · exact hu
    · split at h
      · cases h
      · exact ride_seen h u (by rw [mem_or, hu, Bool.true_or])

/-- If the squares on the way are empty, the way is there. -/
theorem line_of_ride {b : Board} {occ : UInt64} {d : Int × Int} {t : Square} {w : UInt64} (free : ∀ u, mem w u = true → b[u] = none) :
    ∀ {n s seen}, (t, w) ∈ ride occ (path d n s) seen → t ∈ b.line d n s
  | 0, s, seen, h => by simp [path, ride] at h
  | n + 1, s, seen, h => by
    rw [path] at h; rw [Board.line]
    cases e : s.step d with
    | none => simp [e, ride] at h
    | some v =>
      simp only [e, ride, List.mem_cons, Prod.mk.injEq] at h ⊢
      rcases h with ⟨rfl, _⟩ | h
      · exact Or.inl rfl
      · split at h
        · cases h
        · have : b[v] = none := free v (ride_seen h v (by simp))
          rw [ite_eq_left this]; exact Or.inr (line_of_ride free h)

/-- A queen stands on `v`, and nobody stands on the squares before `t`: she attacks `t`. -/
theorem attacks_of_rides {b : Board} {occ : UInt64} {c : Side} {v t : Square} {w : UInt64} (h : (t, w) ∈ rides .queen occ v) (free : ∀ u, mem w u = true → b[u] = none) :
    t ∈ b.attacks ⟨c, .queen⟩ v := by
  simp only [rides, reduceCtorEq, ite_false] at h
  obtain ⟨d, hd, h⟩ := List.mem_flatMap.1 h
  exact List.mem_flatMap.2 ⟨d, hd, line_of_ride free h⟩

/-! ## The other way round: from where a set is seen -/

theorem walk_snoc {occ : UInt64} {d : Int × Int} {v s : Square} (st : v.step d = some s) (free : mem occ s = false) :
    ∀ {n t}, mem (walk occ (path d n t)) v = true → mem (walk occ (path d (n + 1) t)) s = true
  | 0, t, h => by simp [path, walk] at h
  | n + 1, t, h => by
    rw [path] at h ⊢
    cases e : t.step d with
    | none => simp [e, walk] at h
    | some u =>
      simp only [e, walk] at h ⊢
      by_cases hu : mem occ u = true
      · simp [hu] at h
      · simp only [hu, Bool.false_eq_true, ite_false, mem_or, mem_single, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
        right
        rcases h with rfl | h
        · rw [path, st]; simp [walk, free]
        · exact walk_snoc st free h

theorem walk_of_line {b : Board} {occ : UInt64} {x y : Int} {t : Square} (full : ∀ u, mem occ u = true → b[u] ≠ none) :
    ∀ {n s}, mem occ s = false → t ∈ b.line (x, y) n s → mem (walk occ (path (-x, -y) n t)) s = true
  | 0, s, _, h => by simp [Board.line] at h
  | n + 1, s, hs, h => by
    rw [Board.line] at h
    cases e : s.step (x, y) with
    | none => simp [e] at h
    | some v =>
      simp only [e, List.mem_cons] at h
      rcases h with rfl | h
      · rw [path, step_back e]; simp [walk, hs]
      · split at h
        · rename_i free
          have hv : mem occ v = false := by cases o : mem occ v with | false => rfl | true => exact absurd free (full v o)
          exact walk_snoc (step_back e) hs (walk_of_line full hv h)
        · cases h

theorem shiftLeft_mem {b n : UInt64} (hn : n.toNat < 64) {s t : Square} (e : t.val + n.toNat = s.val) (h : mem b t = true) : mem (b <<< n) s = true := by
  rw [mem_testBit] at h
  rw [mem_testBit, UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt hn, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  have : s.val - n.toNat = t.val := by omega
  simp only [this, h, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; have := s.isLt; omega

theorem shiftRight_mem {b n : UInt64} (hn : n.toNat < 64) {s t : Square} (e : s.val + n.toNat = t.val) (h : mem b t = true) : mem (b >>> n) s = true := by
  rw [mem_testBit] at h
  rw [mem_testBit, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hn, Nat.testBit_shiftRight, Nat.add_comm, e]; exact h

theorem flood_of_walk {sh : UInt64 → UInt64} {p occ : UInt64} {d : Int × Int} (h : ∀ g X Y, mem g Y = true → Y.step d = some X → mem occ X = false → mem (sh g &&& p) X = true) {X : Square} :
    ∀ n g Y, mem g Y = true → mem (walk occ (path d n Y)) X = true → mem (flood sh p n g) X = true
  | 0, g, Y, _, hX => by simp [path, walk] at hX
  | n + 1, g, Y, hY, hX => by
    rw [path] at hX; rw [flood, mem_or, Bool.or_eq_true]
    cases e : Y.step d with
    | none => simp [e, walk] at hX
    | some Z =>
      simp only [e, walk] at hX
      by_cases hZ : mem occ Z = true
      · simp [hZ] at hX
      · simp only [hZ, Bool.false_eq_true, ite_false, mem_or, mem_single, Bool.or_eq_true, decide_eq_true_eq] at hX
        have one := h g Z Y hY e (by simpa using hZ)
        rcases hX with rfl | hX
        · exact Or.inl one
        · exact Or.inr (flood_of_walk h n _ Z one hX)

theorem slide_of_walk {sh : UInt64 → UInt64} {p occ g : UInt64} {d : Int × Int} (h : ∀ g X Y, mem g Y = true → Y.step d = some X → mem occ X = false → mem (sh g &&& p) X = true) {X Y : Square}
    (hY : mem g Y = true) (hX : mem (walk occ (path d 7 Y)) X = true) : mem (slide sh p g) X = true := by
  have := flood_of_walk h 7 g Y hY hX
  simp only [flood, mem_or, mem_zero, Bool.or_false, Bool.or_eq_true] at this
  simp only [slide, mem_or, Bool.or_eq_true]; exact this

theorem right_mem {s : Square} (h : 1 ≤ s.file) : mem 0xFEFEFEFEFEFEFEFE s = true := by revert s; decide
theorem left_mem {s : Square} (h : s.file ≤ 6) : mem 0x7F7F7F7F7F7F7F7F s = true := by revert s; decide

theorem slides_of_walk {occ g : UInt64} {X Y : Square} {d : Int × Int} (hd : d ∈ around) (hY : mem g Y = true) (hX : mem (walk occ (path d 7 Y)) X = true) : mem (slides (~~~occ) g) X = true := by
  have fr : ∀ {X : Square}, mem occ X = false → mem (~~~occ) X = true := fun h => by simp [h]
  simp only [around, straight, diagonal, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
  simp only [slides, mem_or, Bool.or_eq_true]
  have n1 : (1 : UInt64).toNat = 1 := rfl; have n7 : (7 : UInt64).toNat = 7 := rfl; have n8 : (8 : UInt64).toNat = 8 := rfl; have n9 : (9 : UInt64).toNat = 9 := rfl
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (slide_of_walk (d := (0, 1)) (fun g X Y hY e o => ?_) hY hX)))))))
    rw [step_iff] at e; simp only [Square.file, Square.rank] at e; simp only [mem_and, Bool.and_eq_true]
    exact ⟨shiftLeft_mem (by decide) (by omega) hY, fr o⟩
  · refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (slide_of_walk (d := (0, -1)) (fun g X Y hY e o => ?_) hY hX)))))))
    rw [step_iff] at e; simp only [Square.file, Square.rank] at e; simp only [mem_and, Bool.and_eq_true]
    exact ⟨shiftRight_mem (by decide) (by omega) hY, fr o⟩
  · refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (slide_of_walk (d := (1, 0)) (fun g X Y hY e o => ?_) hY hX))))))
    rw [step_iff] at e; simp only [Square.file, Square.rank] at e; simp only [mem_and, Bool.and_eq_true]
    exact ⟨shiftLeft_mem (by decide) (by omega) hY, fr o, right_mem (by simp only [Square.file]; omega)⟩
  · refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (slide_of_walk (d := (-1, 0)) (fun g X Y hY e o => ?_) hY hX)))))
    rw [step_iff] at e; simp only [Square.file, Square.rank] at e; simp only [mem_and, Bool.and_eq_true]
    exact ⟨shiftRight_mem (by decide) (by omega) hY, fr o, left_mem (by simp only [Square.file]; omega)⟩
  · refine Or.inl (Or.inl (Or.inl (Or.inr (slide_of_walk (d := (1, 1)) (fun g X Y hY e o => ?_) hY hX))))
    rw [step_iff] at e; simp only [Square.file, Square.rank] at e; simp only [mem_and, Bool.and_eq_true]
    exact ⟨shiftLeft_mem (by decide) (by omega) hY, fr o, right_mem (by simp only [Square.file]; omega)⟩
  · refine Or.inl (Or.inl (Or.inr (slide_of_walk (d := (1, -1)) (fun g X Y hY e o => ?_) hY hX)))
    rw [step_iff] at e; simp only [Square.file, Square.rank] at e; simp only [mem_and, Bool.and_eq_true]
    exact ⟨shiftRight_mem (by decide) (by omega) hY, fr o, right_mem (by simp only [Square.file]; omega)⟩
  · refine Or.inl (Or.inr (slide_of_walk (d := (-1, 1)) (fun g X Y hY e o => ?_) hY hX))
    rw [step_iff] at e; simp only [Square.file, Square.rank] at e; simp only [mem_and, Bool.and_eq_true]
    exact ⟨shiftLeft_mem (by decide) (by omega) hY, fr o, left_mem (by simp only [Square.file]; omega)⟩
  · refine Or.inr (slide_of_walk (d := (-1, -1)) (fun g X Y hY e o => ?_) hY hX)
    rw [step_iff] at e; simp only [Square.file, Square.rank] at e; simp only [mem_and, Bool.and_eq_true]
    exact ⟨shiftRight_mem (by decide) (by omega) hY, fr o, left_mem (by simp only [Square.file]; omega)⟩

/-- A queen, a rook or a bishop on `X` that attacks a square of `g`: `slides` has `X`. -/
theorem slides_of_attacks {b : Board} {occ g : UInt64} {c : Side} {x : Kind} {X t : Square} (full : ∀ u, mem occ u = true → b[u] ≠ none) (hx : x = .queen ∨ x = .rook ∨ x = .bishop)
    (hX : mem occ X = false) (ht : mem g t = true) (h : t ∈ b.attacks ⟨c, x⟩ X) : mem (slides (~~~occ) g) X = true := by
  have line : ∀ d ∈ around, t ∈ b.line d 7 X → mem (slides (~~~occ) g) X = true := by
    rintro ⟨x, y⟩ hd hl
    exact slides_of_walk ((by decide : ∀ d ∈ around, (-d.1, -d.2) ∈ around) _ hd) ht (walk_of_line full hX hl)
  rcases hx with rfl | rfl | rfl
  · obtain ⟨d, hd, hl⟩ := List.mem_flatMap.1 h; exact line d hd hl
  · obtain ⟨d, hd, hl⟩ := List.mem_flatMap.1 h; exact line d ((by decide : ∀ d ∈ straight, d ∈ around) d hd) hl
  · obtain ⟨d, hd, hl⟩ := List.mem_flatMap.1 h; exact line d ((by decide : ∀ d ∈ diagonal, d ∈ around) d hd) hl

/-- The same for a rook. -/
def slidesR (p g : UInt64) : UInt64 :=
  slide (· <<< 8) p g ||| slide (· >>> 8) p g ||| slide (· <<< 1) (p &&& 0xFEFEFEFEFEFEFEFE) g ||| slide (· >>> 1) (p &&& 0x7F7F7F7F7F7F7F7F) g
/-- The same for a bishop. -/
def slidesB (p g : UInt64) : UInt64 :=
  let r := p &&& 0xFEFEFEFEFEFEFEFE; let l := p &&& 0x7F7F7F7F7F7F7F7F
  slide (· <<< 9) r g ||| slide (· >>> 7) r g ||| slide (· <<< 7) l g ||| slide (· >>> 9) l g

theorem slidesR_of_walk {occ g : UInt64} {X Y : Square} {d : Int × Int} (hd : d ∈ straight) (hY : mem g Y = true) (hX : mem (walk occ (path d 7 Y)) X = true) : mem (slidesR (~~~occ) g) X = true := by
  have fr : ∀ {X : Square}, mem occ X = false → mem (~~~occ) X = true := fun h => by simp [h]
  simp only [straight, List.mem_cons, List.not_mem_nil, or_false] at hd
  simp only [slidesR, mem_or, Bool.or_eq_true]
  have n1 : (1 : UInt64).toNat = 1 := rfl; have n8 : (8 : UInt64).toNat = 8 := rfl
  rcases hd with rfl | rfl | rfl | rfl
  · refine Or.inl (Or.inl (Or.inl (slide_of_walk (d := (0, 1)) (fun g X Y hY e o => ?_) hY hX)))
    rw [step_iff] at e; simp only [Square.file, Square.rank] at e; simp only [mem_and, Bool.and_eq_true]
    exact ⟨shiftLeft_mem (by decide) (by omega) hY, fr o⟩
  · refine Or.inl (Or.inl (Or.inr (slide_of_walk (d := (0, -1)) (fun g X Y hY e o => ?_) hY hX)))
    rw [step_iff] at e; simp only [Square.file, Square.rank] at e; simp only [mem_and, Bool.and_eq_true]
    exact ⟨shiftRight_mem (by decide) (by omega) hY, fr o⟩
  · refine Or.inl (Or.inr (slide_of_walk (d := (1, 0)) (fun g X Y hY e o => ?_) hY hX))
    rw [step_iff] at e; simp only [Square.file, Square.rank] at e; simp only [mem_and, Bool.and_eq_true]
    exact ⟨shiftLeft_mem (by decide) (by omega) hY, fr o, right_mem (by simp only [Square.file]; omega)⟩
  · refine Or.inr (slide_of_walk (d := (-1, 0)) (fun g X Y hY e o => ?_) hY hX)
    rw [step_iff] at e; simp only [Square.file, Square.rank] at e; simp only [mem_and, Bool.and_eq_true]
    exact ⟨shiftRight_mem (by decide) (by omega) hY, fr o, left_mem (by simp only [Square.file]; omega)⟩

theorem slidesB_of_walk {occ g : UInt64} {X Y : Square} {d : Int × Int} (hd : d ∈ diagonal) (hY : mem g Y = true) (hX : mem (walk occ (path d 7 Y)) X = true) : mem (slidesB (~~~occ) g) X = true := by
  have fr : ∀ {X : Square}, mem occ X = false → mem (~~~occ) X = true := fun h => by simp [h]
  simp only [diagonal, List.mem_cons, List.not_mem_nil, or_false] at hd
  simp only [slidesB, mem_or, Bool.or_eq_true]
  have n7 : (7 : UInt64).toNat = 7 := rfl; have n9 : (9 : UInt64).toNat = 9 := rfl
  rcases hd with rfl | rfl | rfl | rfl
  · refine Or.inl (Or.inl (Or.inl (slide_of_walk (d := (1, 1)) (fun g X Y hY e o => ?_) hY hX)))
    rw [step_iff] at e; simp only [Square.file, Square.rank] at e; simp only [mem_and, Bool.and_eq_true]
    exact ⟨shiftLeft_mem (by decide) (by omega) hY, fr o, right_mem (by simp only [Square.file]; omega)⟩
  · refine Or.inl (Or.inl (Or.inr (slide_of_walk (d := (1, -1)) (fun g X Y hY e o => ?_) hY hX)))
    rw [step_iff] at e; simp only [Square.file, Square.rank] at e; simp only [mem_and, Bool.and_eq_true]
    exact ⟨shiftRight_mem (by decide) (by omega) hY, fr o, right_mem (by simp only [Square.file]; omega)⟩
  · refine Or.inl (Or.inr (slide_of_walk (d := (-1, 1)) (fun g X Y hY e o => ?_) hY hX))
    rw [step_iff] at e; simp only [Square.file, Square.rank] at e; simp only [mem_and, Bool.and_eq_true]
    exact ⟨shiftLeft_mem (by decide) (by omega) hY, fr o, left_mem (by simp only [Square.file]; omega)⟩
  · refine Or.inr (slide_of_walk (d := (-1, -1)) (fun g X Y hY e o => ?_) hY hX)
    rw [step_iff] at e; simp only [Square.file, Square.rank] at e; simp only [mem_and, Bool.and_eq_true]
    exact ⟨shiftRight_mem (by decide) (by omega) hY, fr o, left_mem (by simp only [Square.file]; omega)⟩

/-- A rook on `X` attacks a square of `g`: `slidesR` has `X`. -/
theorem slidesR_of_attacks {b : Board} {occ g : UInt64} {c : Side} {X t : Square} (full : ∀ u, mem occ u = true → b[u] ≠ none)
    (hX : mem occ X = false) (ht : mem g t = true) (h : t ∈ b.attacks ⟨c, .rook⟩ X) : mem (slidesR (~~~occ) g) X = true := by
  obtain ⟨⟨x, y⟩, hd, hl⟩ := List.mem_flatMap.1 h
  exact slidesR_of_walk ((by decide : ∀ d ∈ straight, (-d.1, -d.2) ∈ straight) _ hd) ht (walk_of_line full hX hl)

/-- A bishop on `X` attacks a square of `g`: `slidesB` has `X`. -/
theorem slidesB_of_attacks {b : Board} {occ g : UInt64} {c : Side} {X t : Square} (full : ∀ u, mem occ u = true → b[u] ≠ none)
    (hX : mem occ X = false) (ht : mem g t = true) (h : t ∈ b.attacks ⟨c, .bishop⟩ X) : mem (slidesB (~~~occ) g) X = true := by
  obtain ⟨⟨x, y⟩, hd, hl⟩ := List.mem_flatMap.1 h
  exact slidesB_of_walk ((by decide : ∀ d ∈ diagonal, (-d.1, -d.2) ∈ diagonal) _ hd) ht (walk_of_line full hX hl)

/-- A knight on `X` attacks `Y`: then the leaps from a set with `Y` get to `X`. -/
theorem hop_mem {g : UInt64} {X Y : Square} (hY : mem g Y = true) (h : Y ∈ leaps.filterMap X.step) : mem (hop g) X = true := by
  have col : ∀ X : Square, (1 ≤ X.file → mem 0xFEFEFEFEFEFEFEFE X = true) ∧ (X.file ≤ 6 → mem 0x7F7F7F7F7F7F7F7F X = true) ∧
      (2 ≤ X.file → mem 0xFCFCFCFCFCFCFCFC X = true) ∧ (X.file ≤ 5 → mem 0x3F3F3F3F3F3F3F3F X = true) := by decide
  obtain ⟨c1, c2, c3, c4⟩ := col X
  have n17 : (17 : UInt64).toNat = 17 := rfl; have n15 : (15 : UInt64).toNat = 15 := rfl; have n10 : (10 : UInt64).toNat = 10 := rfl; have n6 : (6 : UInt64).toNat = 6 := rfl
  obtain ⟨d, hd, st⟩ := List.mem_filterMap.1 h
  rw [step_iff] at st
  simp only [hop, mem_or, mem_and, Bool.or_eq_true, Bool.and_eq_true]
  simp only [leaps, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Square.file, Square.rank] at st c1 c2 c3 c4
  · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨shiftRight_mem (by decide) (by omega) hY, c2 (by omega)⟩)))
  · exact Or.inl (Or.inr ⟨shiftRight_mem (by decide) (by omega) hY, c4 (by omega)⟩)
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨shiftLeft_mem (by decide) (by omega) hY, c4 (by omega)⟩))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨shiftLeft_mem (by decide) (by omega) hY, c2 (by omega)⟩))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨shiftLeft_mem (by decide) (by omega) hY, c1 (by omega)⟩))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨shiftLeft_mem (by decide) (by omega) hY, c3 (by omega)⟩)))))
  · exact Or.inr ⟨shiftRight_mem (by decide) (by omega) hY, c3 (by omega)⟩
  · exact Or.inl (Or.inl (Or.inr ⟨shiftRight_mem (by decide) (by omega) hY, c1 (by omega)⟩))

end Solve
