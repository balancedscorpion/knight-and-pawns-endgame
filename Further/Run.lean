import Further.Make
import Proof.Load

/-!
# Table after table

`run` makes the tables of a list, one round after the other, and looks at every row of each table once. A table that is no longer needed is thrown away.

`Good`: White doesn't win anything that the tables on the shelf claim. It stays that way with every round (`round_good`),
so `held` can be believed at the end: Theorem 14.
-/

namespace Solve

namespace Shelf

def empty : Shelf := ⟨{}, {}, {}⟩
def drop (S : Shelf) (m : Key) : Shelf := ⟨S.tabs.erase m, S.duos.erase m, S.waits.erase m⟩

/-- All claims are among claims that keep their word. (`empty` claims only what can't happen.) -/
def Good (S : Shelf) (E : Claims) : Prop := E.Keeps ∧ empty.claims.Le E ∧ S.claims.Le E

section
variable {S A : Shelf} {E : Claims} {m n : Key} {t : Tab} {d : Duo}

/-! Tables that claim nothing that the other ones don't claim, row by row -/

def TabLess : Option Tab → Option Tab → Prop
  | none, none => True
  | some e, some t => e.at_ = t.at_ ∧ (∀ i, rd8 e.b i ≼ rd8 t.b i) ∧ ∀ i, rd8 e.w i ≼ rd8 t.w i
  | _, _ => False
def DuoLess : Option Duo → Option Duo → Prop
  | none, none => True
  | some e, some d => (∀ K k X Y, pick e.b K k X Y ≼ pick d.b K k X Y) ∧ ∀ K k X Y, pick e.w K k X Y ≼ pick d.w K k X Y
  | _, _ => False
def WaitLess : Option Wait → Option Wait → Prop
  | none, none => True
  | some e, some d => (∀ i, rd8 e.b i ≼ rd8 d.b i) ∧ ∀ i, rd8 e.w i ≼ rd8 d.w i
  | _, _ => False

theorem TabLess.rfl : ∀ {t : Option Tab}, TabLess t t
  | none => trivial
  | some _ => ⟨Eq.refl _, fun _ => .rfl, fun _ => .rfl⟩
theorem DuoLess.rfl : ∀ {t : Option Duo}, DuoLess t t
  | none => trivial
  | some _ => ⟨fun _ _ _ _ => .rfl, fun _ _ _ _ => .rfl⟩
theorem WaitLess.rfl : ∀ {t : Option Wait}, WaitLess t t
  | none => trivial
  | some _ => ⟨fun _ => .rfl, fun _ => .rfl⟩

theorem TabLess.rows : ∀ {e t : Option Tab}, TabLess e t → ∀ (m : Key) (K k X Y : Square),
    Tab.ab e m K k ≼ Tab.ab t m K k ∧ Tab.aw e K k ≼ Tab.aw t K k ∧ Tab.qb e m K k X Y ≼ Tab.qb t m K k X Y ∧ Tab.qw e m K k X ≼ Tab.qw t m K k X
  | none, none, _, _, _, _, _, _ => ⟨.rfl, .rfl, .rfl, .rfl⟩
  | some e, some t, ⟨ha, hb, hw⟩, m, K, k, X, Y => by
    simp only [Tab.ab, Tab.aw, Tab.qb, Tab.qw, Tab.block, Tab.small, Tab.big, ha]
    exact ⟨.same .rfl (hb _), .same .rfl (hw _), .same .rfl (hb _), .same .rfl (hw _)⟩
theorem DuoLess.rows : ∀ {e d : Option Duo}, DuoLess e d → ∀ (m : Key) (K k X Y : Square), Duo.qb e m K k X Y ≼ Duo.qb d m K k X Y ∧ Duo.qw e K k X Y ≼ Duo.qw d K k X Y
  | none, none, _, _, _, _, _, _ => ⟨.rfl, .rfl⟩
  | some _, some _, ⟨hb, hw⟩, _, K, k, X, Y => ⟨hb K k X Y, hw K k X Y⟩

/-- What a shelf claims about `n` depends on the tables for `n` only, and with smaller tables it claims less. -/
theorem claims_less (h : TabLess A.tabs[n]? S.tabs[n]?) (h' : DuoLess A.duos[n]? S.duos[n]?) (h'' : WaitLess A.waits[n]? S.waits[n]?) : A.claims.LeAt S.claims n := by
  have qw : ∀ {K k X Y}, A.qw n K k X Y ≼ S.qw n K k X Y := .same .rfl (.same .rfl (.same (h'.rows n _ _ _ _).2 (h.rows n _ _ _ default).2.2.2))
  constructor <;> intros
  · exact .same .rfl (.same .rfl (h.rows n _ _ default default).1)
  · exact .same .rfl (.same .rfl (h.rows n _ _ default default).2.1)
  · exact .same .rfl (.same .rfl (.same (h'.rows n _ _ _ _).1 (h.rows n _ _ _ _).2.2.1))
  · exact qw
  · exact .same .rfl (.same .rfl (.same (.ite (qw _) .rfl) (.gather fun X _ => .ite ((h.rows n _ _ X default).2.2.2 _) .rfl)))
  · show A.tb n _ _ _ ≼ S.tb n _ _ _
    unfold tb
    match A.waits[n]?, S.waits[n]?, h'' with
    | none, none, _ => exact .rfl
    | some _, some _, h => exact h.1 _
  · show A.tw n _ _ _ ≼ S.tw n _ _ _
    unfold tw
    match A.waits[n]?, S.waits[n]?, h'' with
    | none, none, _ => exact .rfl
    | some _, some _, h => exact h.2 _

theorem claims_same (h : A.tabs[n]? = S.tabs[n]?) (h' : A.duos[n]? = S.duos[n]?) (h'' : A.waits[n]? = S.waits[n]?) (le : S.claims.LeAt E n) : A.claims.LeAt E n :=
  (claims_less (h ▸ .rfl) (h' ▸ .rfl) (h'' ▸ .rfl)).trans le

theorem good_empty : empty.Good empty.claims :=
  ⟨Claims.keeps_of_at fun m => at_of (fun _ t h => by simp [empty] at h) (fun _ d h => by simp [empty] at h) (fun d h => by simp [empty] at h), fun _ => .rfl, fun _ => .rfl⟩

/-- Fewer tables: that can't hurt. -/
theorem Good.drop (h : S.Good E) : (S.drop m).Good E := by
  refine ⟨h.1, h.2.1, fun n => ?_⟩
  by_cases e : m = n
  · subst e
    exact claims_same (S := empty) (by simp [Shelf.drop, empty]) (by simp [Shelf.drop, empty]) (by simp [Shelf.drop, empty]) (h.2.1 m)
  · exact claims_same (S := S) (by simp [Shelf.drop, Std.HashMap.getElem?_erase, e]) (by simp [Shelf.drop, Std.HashMap.getElem?_erase, e]) (by simp [Shelf.drop, Std.HashMap.getElem?_erase, e]) (h.2.2 n)

theorem Good.drops : ∀ {l : List Key} {S : Shelf}, S.Good E → (l.foldl Shelf.drop S).Good E
  | [], _, h => h
  | _ :: l, _, h => Good.drops (l := l) h.drop

/-- The words of a whole block where White's second man is on the last rank. That's all that is asked for when he has just been made. -/
def lastRank (a : ByteArray) : ByteArray := (List.range 4096).foldl (fun r i => r ++ a.extract ((i * 64 + 56) * 8) ((i * 64 + 64) * 8)) (ByteArray.emptyWithCapacity 262144)
/-- The squares of Black's man on the first rank. That's all that is asked for when he has just been made. (One byte more, to tell the two apart by their size.) -/
def firstRank (a : ByteArray) : ByteArray := ((List.range 262144).foldl (fun r i => r.push (a.get! (8 * i))) (ByteArray.emptyWithCapacity 262145)).push 0

/-- One half of the table for `m` isn't needed any more, or, if White has two men and Black has one, only for men who have just been made. (`black`: the half with Black to move) -/
structure Cut where
  m : Key
  black : Bool
  gone : Bool

/-- Do these blocks claim nothing that those don't claim? -/
def lessThan (e d : Array ByteArray) : Bool := e.size = 0 ||
  (Square.all.map fun K => Task.spawn fun _ =>
    let e := slab (some ⟨e, #[]⟩) Duo.b K
    let d := slab (some ⟨d, #[]⟩) Duo.b K
    upto (fun k => upto (fun X => let i := k.val * 64 + X.val; upto (fun Y => within (e.get i Y) (d.get i Y)) 64) 64) 64).all (·.get)

theorem lessThan_rows {e d : Array ByteArray} (h : lessThan e d = true) (K k X Y : Square) : pick e K k X Y ≼ pick d K k X Y := by
  rw [lessThan, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · intro q hq; simp [pick, h] at hq
  · simp only [List.all_map, List.all_eq_true, Function.comp_apply] at h
    have h := upto_true (upto_true (upto_true (h K (Square.mem_all K)) k k.isLt) X X.isLt) Y Y.isLt
    simp only [slab_get] at h
    exact fun _ => within_mem h

/-- What is left of these blocks. If that claimed anything else (it doesn't), everything would stay as it is. -/
def fewer (f : ByteArray → ByteArray) (gone : Bool) (a : Array ByteArray) : Array ByteArray :=
  let e := if gone then #[] else a.map f
  if lessThan e a then e else a

theorem fewer_rows {f : ByteArray → ByteArray} {gone : Bool} {a : Array ByteArray} (K k X Y : Square) : pick (fewer f gone a) K k X Y ≼ pick a K k X Y := by
  unfold fewer
  simp only
  generalize (if gone then #[] else a.map f) = e
  by_cases h : lessThan e a = true
  · rw [ite_eq_left h]; exact lessThan_rows h K k X Y
  · rw [ite_eq_right h]; exact .rfl

def cut (S : Shelf) (c : Cut) : Shelf where
  tabs := match S.tabs[c.m]? with
    | none => S.tabs
    | some t => S.tabs.insert c.m (if c.black then { t with b := .empty } else { t with w := .empty })
  duos := match S.duos[c.m]? with
    | none => S.duos
    | some d => S.duos.insert c.m (if c.black then { d with b := fewer lastRank c.gone d.b } else { d with w := fewer firstRank c.gone d.w })
  waits := match S.waits[c.m]? with
    | none => S.waits
    | some d => S.waits.insert c.m (if c.black then { d with b := .empty } else { d with w := .empty })

theorem nothing (i : Nat) (a : UInt64) : rd8 .empty i ≼ a := fun q hq => by simp [rd8_empty] at hq

theorem cut_less {c : Cut} : TabLess (S.cut c).tabs[n]? S.tabs[n]? ∧ DuoLess (S.cut c).duos[n]? S.duos[n]? ∧ WaitLess (S.cut c).waits[n]? S.waits[n]? := by
  unfold Shelf.cut
  refine ⟨?_, ?_, ?_⟩ <;> simp only <;> split
  · exact .rfl
  · rename_i t ht
    rw [Std.HashMap.getElem?_insert]
    split
    · rename_i e; obtain rfl : c.m = n := by simpa using e
      rw [ht]; cases c.black
      · exact ⟨rfl, fun _ => .rfl, fun i => nothing i _⟩
      · exact ⟨rfl, fun i => nothing i _, fun _ => .rfl⟩
    · exact .rfl
  · exact .rfl
  · rename_i d hd
    rw [Std.HashMap.getElem?_insert]
    split
    · rename_i e; obtain rfl : c.m = n := by simpa using e
      rw [hd]; cases c.black
      · exact ⟨fun _ _ _ _ => .rfl, fewer_rows⟩
      · exact ⟨fewer_rows, fun _ _ _ _ => .rfl⟩
    · exact .rfl
  · exact .rfl
  · rename_i d hd
    rw [Std.HashMap.getElem?_insert]
    split
    · rename_i e; obtain rfl : c.m = n := by simpa using e
      rw [hd]; cases c.black
      · exact ⟨fun _ => .rfl, fun i => nothing i _⟩
      · exact ⟨fun i => nothing i _, fun _ => .rfl⟩
    · exact .rfl

/-- Smaller tables: that can't hurt either. -/
theorem Good.cut {c : Cut} (h : S.Good E) : (S.cut c).Good E :=
  ⟨h.1, h.2.1, fun n => (claims_less cut_less.1 cut_less.2.1 cut_less.2.2).trans (h.2.2 n)⟩

theorem Good.cuts : ∀ {l : List Cut} {S : Shelf}, S.Good E → (l.foldl Shelf.cut S).Good E
  | [], _, h => h
  | _ :: l, _, h => Good.cuts (l := l) h.cut

/-- **New tables that pass.** They may look things up in each other. -/
theorem Good.join (h : S.Good E) (T : ∀ n, (A.TabFine n ∧ A.DuoFine n ∧ A.WaitFine n) ∨ (A.tabs[n]? = S.tabs[n]? ∧ A.duos[n]? = S.duos[n]? ∧ A.waits[n]? = S.waits[n]?)) : A.Good (E.or A.claims) := by
  refine ⟨h.1.join fun n => ?_, fun n => (h.2.1 n).trans (Claims.le_or_left n), Claims.le_or_right⟩
  rcases T n with f | ⟨e, e', e''⟩
  · exact (at_of (fun _ => f.1) (fun _ => f.2.1) f.2.2).mono Claims.le_or_right
  · exact ((h.1.at n).less (claims_same e e' e'' (h.2.2 n))).mono Claims.le_or_left

end

/-- All tables for `m` pass. -/
def fineAt (S : Shelf) (m : Key) : Bool :=
  let S := S.fresh
  let m := m.fresh
  (match S.tabs[m]? with | none => true | some t => S.swiftTab m t) && (match S.duos[m]? with | none => true | some _ => S.swiftDuo m) &&
  (match S.waits[m]? with | none => true | some _ => S.swiftWait m)

theorem fineAt_spec {S : Shelf} {m : Key} (h : S.fineAt m = true) : S.TabFine m ∧ S.DuoFine m ∧ S.WaitFine m := by
  unfold fineAt at h
  rw [m.fresh_eq, S.fresh_eq] at h
  simp only at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  refine ⟨fun t ht => ?_, fun d hd => ?_, fun d hd => ?_⟩
  · rw [ht] at h; exact swiftTab_fine h.1.1
  · rw [hd] at h; exact swiftDuo_fine h.1.2
  · rw [hd] at h; exact swiftWait_fine h.2

/-- What is made in one round: a table for each of `tabs`, for these squares of Black's king, one for each of `duos`, where White has two men,
    and one for each of `waits`, where he has two knights and Black waits. Afterwards some of the tables get smaller (`cuts`), and `drop` isn't needed any more. -/
structure Round where
  tabs : List (Key × List Square)
  duos : List Key
  waits : List Key
  cuts : List Cut
  drop : List Key

/-- One round: make the tables, put them on the shelf, look at every row of them, and throw away what isn't needed any more. -/
def round (S : Shelf) (r : Round) : Option Shelf :=
  let made := (r.tabs.map fun e => (e.1, Task.spawn fun _ => Make.work S.fresh e.1.fresh e.2)).map fun e => (e.1, e.2.get)
  let still := (r.waits.map fun m => (m, Task.spawn fun _ => Make.wait S.fresh m.fresh)).map fun e => (e.1, e.2.get)
  let pairs := (r.duos.map fun m => (m, Task.spawn fun _ => Make.duo S.fresh m.fresh)).map fun e => (e.1, e.2.get)
  let A : Shelf := ⟨S.tabs.insertMany made, S.duos.insertMany pairs, S.waits.insertMany still⟩
  let tests := (made.map (·.1) ++ (pairs.map (·.1) ++ still.map (·.1))).map fun m => Task.spawn fun _ => A.fineAt m
  if tests.all (·.get) then some (r.drop.foldl drop (r.cuts.foldl cut A)) else none

theorem good_round {S A : Shelf} {E : Claims} {r : Round} (h : S.Good E) (hr : S.round r = some A) : ∃ E, A.Good E := by
  unfold round at hr
  simp only at hr
  generalize (r.tabs.map fun e => (e.1, Task.spawn fun _ => Make.work S.fresh e.1.fresh e.2)).map (fun e => (e.1, e.2.get)) = made at hr
  generalize (r.waits.map fun m => (m, Task.spawn fun _ => Make.wait S.fresh m.fresh)).map (fun e => (e.1, e.2.get)) = still at hr
  generalize (r.duos.map fun m => (m, Task.spawn fun _ => Make.duo S.fresh m.fresh)).map (fun e => (e.1, e.2.get)) = pairs at hr
  split at hr
  · rename_i ok
    cases hr
    simp only [List.all_map, List.all_append, Bool.and_eq_true, List.all_eq_true, Function.comp_apply] at ok
    have g := h.join (A := ⟨S.tabs.insertMany made, S.duos.insertMany pairs, S.waits.insertMany still⟩) fun n => by
      by_cases h1 : n ∈ made.map (·.1)
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h1; exact Or.inl (fineAt_spec (ok.1 e he))
      by_cases h2 : n ∈ pairs.map (·.1)
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h2; exact Or.inl (fineAt_spec (ok.2.1 e he))
      by_cases h3 : n ∈ still.map (·.1)
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h3; exact Or.inl (fineAt_spec (ok.2.2 e he))
      exact Or.inr ⟨Std.HashMap.getElem?_insertMany_list_of_contains_eq_false (by simpa using h1), Std.HashMap.getElem?_insertMany_list_of_contains_eq_false (by simpa using h2),
        Std.HashMap.getElem?_insertMany_list_of_contains_eq_false (by simpa using h3)⟩
    exact ⟨_, g.cuts.drops⟩
  · cases hr

/-- All rounds. -/
def run : List Round → Shelf → Option Shelf
  | [], S => some S
  | r :: l, S => (S.round r).bind (run l)

theorem good_run : ∀ {l : List Round} {S A : Shelf} {E : Claims}, S.Good E → run l S = some A → ∃ E, A.Good E
  | [], _, _, _, h, e => by cases e; exact ⟨_, h⟩
  | r :: l, S, A, _, h, e => by
    obtain ⟨S', h1, h2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, h'⟩ := good_round h h1
    exact good_run h' h2

/-- **Theorem 14.** What the tables claim at the end of a run White doesn't win. -/
theorem run_holds {l : List Round} {A : Shelf} (h : run l empty = some A) {p : Position} (hp : A.claims.Calm p ∨ A.claims.Start p) : ¬ Wins .white p := by
  obtain ⟨E, k, _, le⟩ := good_run good_empty h
  exact k.holds (hp.imp (calm_le le) fun h => (start_le le h).firm)

end Shelf

end Solve
