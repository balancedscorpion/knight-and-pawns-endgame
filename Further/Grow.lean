import Further.Draw

/-!
# More claims don't hurt

If the tables claim more, every check that went well before goes well again: `Claims.At.mono`. So claims that were checked at different times,
each with the tables that were there then, may be put together (`Claims.At.or`). That's why a table can be thrown away
as soon as no other table needs it any more (`Further/Run.lean`).
-/

namespace Solve

open Scene

/-- Every square of `a` is in `b`. -/
def Sub (a b : UInt64) : Prop := ∀ q, mem a q = true → mem b q = true
@[inherit_doc] infix:50 " ≼ " => Sub

section
variable {a b a' b' : UInt64} {t k : Square}

theorem Sub.rfl : a ≼ a := fun _ h => h
theorem Sub.trans {c : UInt64} (h : a ≼ b) (h' : b ≼ c) : a ≼ c := fun q hq => h' q (h q hq)
theorem sub_or_left : a ≼ a ||| b := fun q h => by rw [mem_or, h]; rfl
theorem sub_or_right : b ≼ a ||| b := fun q h => by rw [mem_or, h, Bool.or_true]
theorem Sub.or (h : a ≼ a') (h' : b ≼ b') : a ||| b ≼ a' ||| b' := fun q hq => by
  rw [mem_or, Bool.or_eq_true] at hq ⊢; exact hq.imp (h q) (h' q)
theorem Sub.and (h : a ≼ a') (h' : b ≼ b') : a &&& b ≼ a' &&& b' := fun q hq => by
  rw [mem_and, Bool.and_eq_true] at hq ⊢; exact hq.imp (h q) (h' q)
theorem Sub.not (h : a ≼ a') : ~~~a' ≼ ~~~a := fun q hq => by
  rw [mem_not, Bool.not_eq_true'] at hq ⊢
  cases e : mem a q with
  | false => exact Eq.refl _
  | true => rw [h q e] at hq; cases hq
theorem Sub.less (h : a ≼ a') : less a t ≼ less a' t := h.and Sub.rfl
theorem Sub.ite {p p' : Prop} [Decidable p] [Decidable p'] (hp : p → p') (h : a ≼ b) : (if p then a else 0) ≼ (if p' then b else 0) := by
  intro q hq
  split at hq
  · rename_i h1; rw [ite_eq_left (hp h1)]; exact h q hq
  · simp at hq
theorem Sub.same {p : Prop} [Decidable p] {c d c' d' : UInt64} (h : c ≼ c') (h' : d ≼ d') : (if p then c else d) ≼ (if p then c' else d') := by
  split <;> assumption
theorem Sub.after (h : a ≼ a') : after a k t ≼ after a' k t := (Sub.less h).or (Sub.ite (h k) Sub.rfl)
theorem Sub.gather {α : Type} {f g : α → UInt64} {l : List α} (h : ∀ e ∈ l, f e ≼ g e) : gather f l ≼ gather g l := fun q hq => by
  obtain ⟨e, he, hq⟩ := mem_gather.1 hq; exact mem_gather.2 ⟨e, he, h e he q hq⟩
theorem ne_zero_of {w : UInt64} {s : Square} (h : mem w s = true) : (w == 0) = false := by
  cases e : w == 0 with
  | false => rfl
  | true => rw [beq_iff_eq] at e; subst e; simp at h
theorem mem_every_of {α : Type} {f : α → UInt64} {q : Square} : ∀ {l : List α} {a : UInt64}, mem a q = true → (∀ e ∈ l, mem (f e) q = true) → mem (every f l a) q = true
  | [], a, ha, _ => ha
  | e :: l, a, ha, h => by
    rw [every, ite_eq_right (by simpa using ne_zero_of ha)]
    exact mem_every_of (by rw [mem_and, ha, h e (by simp)]; rfl) fun e' he => h e' (List.mem_cons_of_mem _ he)
theorem Sub.every {α : Type} {f g : α → UInt64} {l : List α} (h : ∀ e ∈ l, f e ≼ g e) (ha : a ≼ a') : every f l a ≼ every g l a' := fun q hq => by
  obtain ⟨h1, h2⟩ := mem_every hq; exact mem_every_of (ha q h1) fun e he => h e he q (h2 e he)

/-! ## Lines and jumps -/

theorem Sub.shl {n : UInt64} (hn : n.toNat < 64) (h : a ≼ b) : a <<< n ≼ b <<< n := fun q hq => by
  rw [mem_testBit, UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt hn, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft] at hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
  obtain ⟨_, h1, h2⟩ := hq
  have lt := q.isLt
  refine shiftLeft_mem hn (t := ⟨q.val - n.toNat, by omega⟩) (by show q.val - n.toNat + n.toNat = q.val; omega) (h _ ?_)
  rw [mem_testBit]; exact h2
theorem Sub.shr {n : UInt64} (hn : n.toNat < 64) (h : a ≼ b) : a >>> n ≼ b >>> n := fun q hq => by
  rw [mem_testBit, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hn, Nat.testBit_shiftRight] at hq
  have lt : n.toNat + q.val < 64 := by
    apply Classical.byContradiction; intro no
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega)))] at hq; cases hq
  refine shiftRight_mem hn (t := ⟨n.toNat + q.val, lt⟩) (by show q.val + n.toNat = n.toNat + q.val; omega) (h _ ?_)
  rw [mem_testBit]; exact hq

theorem Sub.slide {sh : UInt64 → UInt64} {p : UInt64} (hs : ∀ {a b}, a ≼ b → sh a ≼ sh b) (h : a ≼ b) : slide sh p a ≼ slide sh p b := by
  have h1 := (hs h).and (Sub.rfl (a := p))
  have h2 := (hs h1).and (Sub.rfl (a := p))
  have h3 := (hs h2).and (Sub.rfl (a := p))
  have h4 := (hs h3).and (Sub.rfl (a := p))
  have h5 := (hs h4).and (Sub.rfl (a := p))
  have h6 := (hs h5).and (Sub.rfl (a := p))
  have h7 := (hs h6).and (Sub.rfl (a := p))
  exact h1.or (h2.or (h3.or (h4.or (h5.or (h6.or h7)))))
theorem Sub.slideL {n p : UInt64} (hn : n.toNat < 64) (h : a ≼ b) : Solve.slide (· <<< n) p a ≼ Solve.slide (· <<< n) p b := Sub.slide (fun h => Sub.shl hn h) h
theorem Sub.slideR {n p : UInt64} (hn : n.toNat < 64) (h : a ≼ b) : Solve.slide (· >>> n) p a ≼ Solve.slide (· >>> n) p b := Sub.slide (fun h => Sub.shr hn h) h

theorem Sub.hop (h : a ≼ b) : hop a ≼ hop b :=
  (((((((Sub.shl (by decide) h).and Sub.rfl).or ((Sub.shl (by decide) h).and Sub.rfl)).or ((Sub.shl (by decide) h).and Sub.rfl)).or ((Sub.shl (by decide) h).and Sub.rfl)).or
    ((Sub.shr (by decide) h).and Sub.rfl)).or ((Sub.shr (by decide) h).and Sub.rfl)).or ((Sub.shr (by decide) h).and Sub.rfl) |>.or ((Sub.shr (by decide) h).and Sub.rfl)
theorem Sub.slides {p : UInt64} (h : a ≼ b) : slides p a ≼ slides p b :=
  ((((((h.slideL (by decide)).or (h.slideR (by decide))).or (h.slideL (by decide))).or (h.slideR (by decide))).or (h.slideL (by decide))).or (h.slideR (by decide))).or (h.slideL (by decide)) |>.or
    (h.slideR (by decide))
theorem Sub.slidesR {p : UInt64} (h : a ≼ b) : slidesR p a ≼ slidesR p b :=
  ((h.slideL (by decide)).or (h.slideR (by decide))).or (h.slideL (by decide)) |>.or (h.slideR (by decide))
theorem Sub.slidesB {p : UInt64} (h : a ≼ b) : slidesB p a ≼ slidesB p b :=
  ((h.slideL (by decide)).or (h.slideR (by decide))).or (h.slideL (by decide)) |>.or (h.slideR (by decide))
theorem Sub.leads {z : Kind} {occ : UInt64} (h : a ≼ b) : leads z occ a ≼ leads z occ b := by
  unfold Solve.leads; split
  · exact h.slides
  · split
    · exact h.hop
    · exact Sub.rfl
theorem Sub.goes {z : Kind} {occ : UInt64} (h : a ≼ b) : goes z occ a ≼ goes z occ b := by
  unfold Solve.goes; split
  · exact h.slides
  · split
    · exact h.hop
    · split
      · exact h.slidesR
      · split
        · exact h.slidesB
        · exact Sub.rfl

end

/-! ## More claims -/

/-- About `m` the tables `D` claim at least what `C` claim. -/
structure Claims.LeAt (C D : Claims) (m : Key) : Prop where
  ab : ∀ {K k}, C.ab m K k ≼ D.ab m K k
  aw : ∀ {K k}, C.aw m K k ≼ D.aw m K k
  qb : ∀ {K k X Y}, C.qb m K k X Y ≼ D.qb m K k X Y
  qw : ∀ {K k X Y}, C.qw m K k X Y ≼ D.qw m K k X Y
  new : ∀ {t K k}, C.new m t K k ≼ D.new m t K k
  tb : ∀ {K k Y}, C.tb m K k Y ≼ D.tb m K k Y
  tw : ∀ {K k Y}, C.tw m K k Y ≼ D.tw m K k Y

/-- The same for every `m`. -/
def Claims.Le (C D : Claims) : Prop := ∀ m, C.LeAt D m

/-- Both claims together. -/
def Claims.or (C D : Claims) : Claims where
  ab m K k := C.ab m K k ||| D.ab m K k
  aw m K k := C.aw m K k ||| D.aw m K k
  qb m K k X Y := C.qb m K k X Y ||| D.qb m K k X Y
  qw m K k X Y := C.qw m K k X Y ||| D.qw m K k X Y
  new m t K k := C.new m t K k ||| D.new m t K k
  tb m K k Y := C.tb m K k Y ||| D.tb m K k Y
  tw m K k Y := C.tw m K k Y ||| D.tw m K k Y

section
variable {C D E : Claims} {m : Key} {K k X Y t s : Square}

theorem Claims.LeAt.rfl : C.LeAt C m := ⟨Sub.rfl, Sub.rfl, Sub.rfl, Sub.rfl, Sub.rfl, Sub.rfl, Sub.rfl⟩
theorem Claims.LeAt.trans (h : C.LeAt D m) (h' : D.LeAt E m) : C.LeAt E m :=
  ⟨h.ab.trans h'.ab, h.aw.trans h'.aw, h.qb.trans h'.qb, h.qw.trans h'.qw, h.new.trans h'.new, h.tb.trans h'.tb, h.tw.trans h'.tw⟩
theorem Claims.le_or_left : C.Le (C.or D) := fun _ => ⟨sub_or_left, sub_or_left, sub_or_left, sub_or_left, sub_or_left, sub_or_left, sub_or_left⟩
theorem Claims.le_or_right : D.Le (C.or D) := fun _ => ⟨sub_or_right, sub_or_right, sub_or_right, sub_or_right, sub_or_right, sub_or_right, sub_or_right⟩

/-- More claims, more scenes from which Black holds. -/
theorem calm_le (le : C.Le D) {p : Position} (h : C.Calm p) : D.Calm p := by
  obtain ⟨h1, h2, h3, d, on, f, h⟩ := h
  refine ⟨h1, h2, h3, d, on, f, h.imp id fun h => ?_⟩
  simp only [Claims.W, Claims.w] at h ⊢
  split at h
  · rename_i hz
    rw [ite_eq_left hz]
    exact (le _).qw _ h
  · rename_i hz
    rw [ite_eq_right hz]
    rw [Bool.and_eq_true] at h ⊢
    exact ⟨h.1, (le _).aw _ h.2⟩

/-- Black is to move, nobody is in check, and the tables claim that he holds. -/
def Claims.Start (C : Claims) (p : Position) : Prop :=
  p.turn = .black ∧ p.board.inCheck .white = false ∧ p.jumped = none ∧ ∃ d : Scene, d.On p.board ∧ d.Fits ∧ C.B d = true

theorem Claims.Start.firm {p : Position} (h : C.Start p) : C.Firm p := by
  obtain ⟨h1, h2, h3, d, on, f, h⟩ := h
  exact ⟨h1, h2, fun u e => (by rw [h3] at e; cases e), Or.inl ⟨d, on, f, Or.inr h⟩⟩

theorem start_le (le : C.Le D) {p : Position} (h : C.Start p) : D.Start p := by
  obtain ⟨h1, h2, h3, d, on, f, h⟩ := h
  refine ⟨h1, h2, h3, d, on, f, ?_⟩
  simp only [Claims.B, Claims.b] at h ⊢
  split at h
  · rename_i hz
    rw [ite_eq_left hz]
    exact (le _).qb _ h
  · rename_i hz
    rw [ite_eq_right hz]
    rw [Bool.and_eq_true] at h ⊢
    exact ⟨h.1, (le _).ab _ h.2⟩

theorem lost_sub {f g : Key → Square → Square → UInt64} (h : ∀ m X Y, f m X Y ≼ g m X Y) : lost m K X Y t f ≼ lost m K X Y t g := by
  unfold lost; split
  · exact h _ _ _
  · split
    · exact h _ _ _
    · exact h _ _ _

theorem or_true_imp {a b b' : Bool} (hb : b = true → b' = true) (hh : (a || b) = true) : (a || b') = true := by
  rw [Bool.or_eq_true] at hh ⊢; exact hh.imp id hb
theorem and_true_imp {a b b' : Bool} (hb : b = true → b' = true) (hh : (a && b) = true) : (a && b') = true := by
  rw [Bool.and_eq_true] at hh ⊢; exact hh.imp id hb

theorem lostA_sub {f g : Key → UInt64} (h : ∀ m, f m ≼ g m) : lostA m K t f ≼ lostA m K t g := by
  unfold lostA; exact (h _).less.or (Sub.ite (fun hh => ⟨hh.1, h _ _ hh.2⟩) Sub.rfl)

variable (h : C.Le D)
include h

theorem pushQ_sub {men : UInt64} : pushQ C m K k X Y men s ≼ pushQ D m K k X Y men s := by
  unfold pushQ
  refine Sub.or ?_ (Sub.gather fun t _ => Sub.ite id (lost_sub fun m X Y => (h _).qw))
  split
  · exact Sub.rfl
  · refine Sub.same Sub.rfl (Sub.or (h _).qw.less (Sub.same ?_ Sub.rfl))
    split
    · exact Sub.rfl
    · exact Sub.same Sub.rfl (h _).qw.less.less

theorem kingQ_sub : kingQ C m K X Y t ≼ kingQ D m K X Y t := by
  unfold kingQ; exact Sub.same Sub.rfl (lost_sub fun m X Y => (h _).qw).less

theorem takeQ_sub {men : UInt64} : takeQ C m K k X Y men t ≼ takeQ D m K k X Y men t := by
  unfold takeQ; exact Sub.ite (lost_sub (fun m X Y => (h _).qw) t) Sub.rfl

theorem blackQ_sub : blackQ C m K k X Y ≼ blackQ D m K k X Y := by
  unfold blackQ
  exact Sub.same Sub.rfl ((((((Sub.rfl).or (Sub.gather fun t _ => kingQ_sub h)).or (Sub.leads ((h _).qw.and Sub.rfl))).or (Sub.gather fun t _ => takeQ_sub h)).or (Sub.gather fun s _ => pushQ_sub h)).or Sub.rfl)

theorem heir_sub (hh : heir C m K k X Y = true) : heir D m K k X Y = true := by
  unfold heir at hh ⊢
  obtain ⟨v, hv, hh⟩ := List.any_eq_true.1 hh
  exact List.any_eq_true.2 ⟨v, hv, (h _).qb _ hh⟩

theorem answers_sub : answers C m K k X Y ≼ answers D m K k X Y := by
  unfold answers
  exact (((Sub.rfl).or (Sub.gather fun t _ => Sub.same (kingQ_sub h) Sub.rfl)).or (Sub.gather fun t _ => takeQ_sub h)).or (h _).qb

theorem newQ_sub : newQ C m K k X s t ≼ newQ D m K k X s t := by
  unfold newQ
  exact Sub.same Sub.rfl (Sub.same ((answers_sub h).and (answers_sub h)) ((answers_sub h).and (answers_sub h)))

theorem noQueen_sub (hn : noQueen C m K k X s t = true) : noQueen D m K k X s t = true := by
  unfold noQueen at hn ⊢
  split at hn
  · cases hn
  · rename_i h1; rw [ite_eq_right h1]
    split at hn
    · rename_i h2; rw [ite_eq_left h2]
      exact List.all_eq_true.2 fun x hx => (h _).ab _ (List.all_eq_true.1 hn x hx)
    · rename_i h2; rw [ite_eq_right h2]
      rw [Bool.and_eq_true] at hn ⊢
      exact ⟨hn.1, List.all_eq_true.2 fun x hx => (h _).ab _ (List.all_eq_true.1 hn.2 x hx)⟩

theorem pawnQ_sub : pawnQ C m K k X Y s ≼ pawnQ D m K k X Y s := by
  unfold pawnQ
  refine Sub.and (Sub.and ?_ ?_) (Sub.every (fun t _ => ?_) Sub.rfl)
  · split
    · exact Sub.rfl
    · exact Sub.same Sub.rfl (Sub.or Sub.rfl (Sub.same (newQ_sub h) (h _).qb))
  · refine Sub.same ?_ Sub.rfl
    split
    · exact Sub.same Sub.rfl (Sub.or Sub.rfl (h _).qb)
    · exact Sub.rfl
  · exact Sub.same (Sub.same (newQ_sub h) (h _).qb) (Sub.same Sub.rfl (Sub.or Sub.rfl (Sub.ite (noQueen_sub h) Sub.rfl)))

theorem whiteQ_sub : whiteQ C m K k X Y ≼ whiteQ D m K k X Y := by
  unfold whiteQ
  have kings := Sub.every (l := nbrs[K]) (a := all) (a' := all) (f := fun t => if mem near[k] t || mem m.V t || (decide (m.x ≠ .pawn) && decide (t = X)) || (decide (m.y ≠ .pawn) && decide (t = Y)) then all else
      after (C.qb (m.hit t) t k (if m.x = .pawn then t else X) (if m.y = .pawn then t else Y)) k t) (g := fun t => if mem near[k] t || mem m.V t || (decide (m.x ≠ .pawn) && decide (t = X)) || (decide (m.y ≠ .pawn) && decide (t = Y)) then all else
      after (D.qb (m.hit t) t k (if m.x = .pawn then t else X) (if m.y = .pawn then t else Y)) k t) (fun t _ => Sub.same Sub.rfl (h _).qb.after) Sub.rfl
  refine Sub.every (fun s _ => pawnQ_sub h) ?_
  have manX := Sub.same (p := m.x = .pawn) kings (Sub.every (l := rides m.x (m.V ||| m.O) X)
    (f := fun e => if e.1 = K || e.1 = k || mem m.V e.1 || mem e.2 K || mem e.2 k || (decide (m.y ≠ .pawn) && (decide (e.1 = Y) || mem e.2 Y)) then all else e.2 ||| after (C.qb (m.hit e.1) K k e.1 Y) k e.1)
    (g := fun e => if e.1 = K || e.1 = k || mem m.V e.1 || mem e.2 K || mem e.2 k || (decide (m.y ≠ .pawn) && (decide (e.1 = Y) || mem e.2 Y)) then all else e.2 ||| after (D.qb (m.hit e.1) K k e.1 Y) k e.1)
    (fun e _ => Sub.same Sub.rfl (Sub.or Sub.rfl (h _).qb.after)) kings)
  exact Sub.same manX (Sub.every (fun e _ => Sub.same Sub.rfl (Sub.or Sub.rfl (h _).qb.after)) manX)

theorem kingA_sub : kingA C m K t ≼ kingA D m K t := by
  unfold kingA; exact Sub.same Sub.rfl (lostA_sub fun m => (h _).aw)

theorem crownA_sub : crownA C m K k s t ≼ crownA D m K k s t := by
  unfold crownA; exact (h _).new.or (h _).new

theorem pushA_sub : pushA C m K k s ≼ pushA D m K k s := by
  unfold pushA
  refine Sub.or ?_ (Sub.gather fun t _ => ?_)
  · split
    · exact Sub.rfl
    · refine Sub.same Sub.rfl (Sub.same (crownA_sub h).less (Sub.or (h _).aw.less (Sub.same ?_ Sub.rfl)))
      split
      · exact Sub.rfl
      · exact Sub.same Sub.rfl (h _).aw.less.less
  · refine Sub.same Sub.rfl (Sub.same (Sub.ite (fun hh => ⟨hh.1, crownA_sub h _ hh.2⟩) Sub.rfl) (Sub.same (h _).aw (Sub.ite (fun hh => ⟨hh.1, (h _).aw _ hh.2⟩) Sub.rfl)))

theorem blackA_sub : blackA C m K k ≼ blackA D m K k := by
  unfold blackA; exact Sub.same Sub.rfl ((Sub.gather fun t _ => kingA_sub h).or (Sub.gather fun s _ => pushA_sub h))

theorem answerA_sub {x u : Kind} : answerA C m K k t x u ≼ answerA D m K k t x u := by
  unfold answerA
  refine Sub.or (Sub.or (Sub.same (h _).aw Sub.rfl) (Sub.gather fun X _ => Sub.ite (fun hh => ?_) Sub.rfl)) (Sub.gather fun s _ => Sub.or (Sub.gather fun X _ => Sub.ite (fun hh => ?_) Sub.rfl) ?_)
  · rw [Bool.and_eq_true] at hh ⊢; exact ⟨hh.1, (h _).aw _ hh.2⟩
  · by_cases r : X.rank = 0
    · rw [ite_eq_left r] at hh ⊢; exact crownA_sub h _ hh
    · rw [ite_eq_right r] at hh ⊢; exact (h _).aw _ hh
  · split
    · exact Sub.rfl
    · exact Sub.same (Sub.gather fun X _ => Sub.ite (fun hh => ⟨hh.1, hh.2.imp ((h _).qw _) ((h _).qw _)⟩) Sub.rfl) Sub.rfl

theorem T_sub : C.T m K k Y ≼ D.T m K k Y := by
  unfold Claims.T; exact Sub.same Sub.rfl ((answerA_sub h).or (h _).tb)

theorem newA_sub : newA C m K k s t ≼ newA D m K k s t := by
  unfold newA
  refine Sub.same (Sub.ite (fun hh => List.all_eq_true.2 fun u hu => (h _).ab _ (List.all_eq_true.1 hh u hu)) Sub.rfl) (Sub.every (fun u _ => T_sub h) Sub.rfl)

theorem pawnA_sub : pawnA C m K k s ≼ pawnA D m K k s := by
  unfold pawnA
  refine Sub.and (Sub.and ?_ ?_) (Sub.every (fun t _ => Sub.same (Sub.same (newA_sub h) (h _).ab) Sub.rfl) Sub.rfl)
  · split
    · exact Sub.rfl
    · exact Sub.same Sub.rfl (Sub.or Sub.rfl (Sub.same (newA_sub h) (h _).ab))
  · refine Sub.same ?_ Sub.rfl
    split
    · exact Sub.same Sub.rfl (Sub.or (Sub.or Sub.rfl (h _).ab) (Sub.gather fun p _ => Sub.ite id (h _).aw))
    · exact Sub.rfl

theorem whiteA_sub : whiteA C m K k ≼ whiteA D m K k := by
  unfold whiteA
  refine Sub.every (fun s _ => pawnA_sub h) ?_
  have kings := Sub.every (l := nbrs[K]) (a := all) (a' := all)
    (f := fun t => if mem near[k] t || mem m.V t then all else if m.x = .pawn then (if mem (C.ab (m.hit t) t k) t then all else 0) else single t ||| C.ab (m.hit t) t k)
    (g := fun t => if mem near[k] t || mem m.V t then all else if m.x = .pawn then (if mem (D.ab (m.hit t) t k) t then all else 0) else single t ||| D.ab (m.hit t) t k)
    (fun t _ => Sub.same Sub.rfl (Sub.same (Sub.ite ((h _).ab _) Sub.rfl) (Sub.or Sub.rfl (h _).ab))) Sub.rfl
  refine Sub.same kings (kings.and (Sub.not (Sub.goes (Sub.or (Sub.and Sub.rfl (Sub.not (h _).ab)) (Sub.gather fun t _ => ?_)))))
  intro q hq
  split at hq
  · simp at hq
  · rename_i no; rw [ite_eq_right fun e => no ((h _).ab _ e)]; exact hq

theorem pushT_sub {s : Square} (hh : pushT C m K k X Y s = true) : pushT D m K k X Y s = true := by
  simp only [pushT, Bool.or_eq_true] at hh ⊢
  rcases hh with hh | hh
  · left
    split at hh
    · cases hh
    · simp only [Bool.and_eq_true, Bool.or_eq_true] at hh ⊢
      refine ⟨hh.1, hh.2.imp ((h _).tw _) fun hh => ⟨hh.1, ?_⟩⟩
      have hh := hh.2
      split at hh
      · cases hh
      · simp only [Bool.and_eq_true] at hh ⊢; exact ⟨hh.1, (h _).tw _ hh.2⟩
  · right
    obtain ⟨t, ht, hh⟩ := List.any_eq_true.1 hh
    refine List.any_eq_true.2 ⟨t, ht, ?_⟩
    simp only [Bool.and_eq_true] at hh ⊢; exact ⟨hh.1, (h _).tw _ hh.2⟩

theorem blackT_sub (hh : blackT C m K k X Y = true) : blackT D m K k X Y = true := by
  simp only [blackT, Bool.or_eq_true, List.any_eq_true] at hh ⊢
  rcases hh with ⟨t, ht, hh⟩ | ⟨s, hs, hh⟩
  · rw [Bool.and_eq_true] at hh; exact Or.inl ⟨t, ht, by rw [Bool.and_eq_true]; exact ⟨hh.1, (h _).tw _ hh.2⟩⟩
  · exact Or.inr ⟨s, hs, pushT_sub h hh⟩

theorem whiteT_sub (hh : whiteT C m K k X Y = true) : whiteT D m K k X Y = true := by
  simp only [whiteT, Bool.and_eq_true, List.all_eq_true] at hh ⊢
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hh
  refine ⟨⟨⟨fun t ht => or_true_imp (T_sub h _) (h1 t ht), fun e he => or_true_imp (T_sub h _) (h2 e he)⟩, fun e he => or_true_imp (T_sub h _) (h3 e he)⟩, fun s hs => ?_⟩
  obtain ⟨⟨h5, h6⟩, h7⟩ := h4 s hs
  refine ⟨⟨?_, ?_⟩, fun t ht => or_true_imp (and_true_imp (T_sub h _)) (h7 t ht)⟩
  · split at h5
    · exact h5
    · exact or_true_imp (and_true_imp (T_sub h _)) h5
  · refine or_true_imp (fun h6 => ?_) h6
    split at h6
    · exact or_true_imp (T_sub h _) h6
    · exact h6

end

/-! ## What is checked for one key -/

/-- What `Claims.Keeps` asks for the claims of `C` about `m`. The places after a move are looked up in `D`. -/
structure Claims.At (C D : Claims) (m : Key) : Prop where
  whiteQ : ∀ {K k X Y q}, m.z ≠ .pawn → m.bare = false → mem (C.qw m K k X Y) q = true → mem (quietQ m K k X Y) q = true ∧ mem (whiteQ D m K k X Y) q = true
  blackQ : ∀ {K k X Y q}, m.z ≠ .pawn → m.bare = false → q ≠ k → mem (C.qb m K k X Y) q = true → mem (blackQ D m K k X Y) q = true
  gone : ∀ {K k X Y}, m.z ≠ .pawn → m.bare = false → mem (C.qb m K k X Y) k = true → (m.y = .pawn ∧ ∀ x ∈ like m.x, mem (D.ab (m.alone x) K k) X = true) ∨ heir D m K k X Y = true
  whiteA : ∀ {K k X}, m.z = .pawn → m.y = .pawn → m.bare = false → mem (C.aw m K k) X = true → mem (quietA m K k) X = true ∧ mem (whiteA D m K k) X = true
  blackA : ∀ {K k X}, m.z = .pawn → m.y = .pawn → m.bare = false → mem (C.ab m K k) X = true → mem (blackA D m K k) X = true ∨ stuck m K k X = true
  new : ∀ {t K k X}, m.z ≠ .pawn → m.y = .pawn → m.bare = false → mem (C.new m t K k) X = true → mem (D.qw m K k X K) t = true
  blackT : ∀ {K k X Y}, m.z = .pawn → m.x ≠ .pawn → m.y ≠ .pawn → mem (C.tb m K k Y) X = true →
    mem (answerA D ⟨.pawn, .pawn, .pawn, m.V, m.O⟩ K k Y m.x m.y) X = true ∨ blackT D m K k X Y = true
  whiteT : ∀ {K k X Y}, m.z = .pawn → m.x ≠ .pawn → m.y ≠ .pawn → mem (C.tw m K k Y) X = true → mem (quietQ m K k X Y) k = true ∧ whiteT D m K k X Y = true

section
variable {C C' D D' E : Claims} {m : Key}

theorem Claims.keeps_of_at (h : ∀ m, C.At C m) : C.Keeps :=
  ⟨(h _).whiteQ, (h _).blackQ, (h _).gone, (h _).whiteA, (h _).blackA, (h _).new, (h _).blackT, (h _).whiteT⟩
theorem Claims.Keeps.at (h : C.Keeps) (m : Key) : C.At C m :=
  ⟨h.whiteQ, h.blackQ, h.gone, h.whiteA, h.blackA, h.new, h.blackT, h.whiteT⟩

/-- With more claims to look things up in, the check still goes well. -/
theorem Claims.At.mono (h : C.At D m) (le : D.Le D') : C.At D' m where
  whiteQ hz hb hq := (h.whiteQ hz hb hq).imp id (whiteQ_sub le _)
  blackQ hz hb ne hq := blackQ_sub le _ (h.blackQ hz hb ne hq)
  gone hz hb hq := (h.gone hz hb hq).imp (fun hh => hh.imp id fun hh x hx => (le _).ab _ (hh x hx)) (heir_sub le)
  whiteA hz hy hb hq := (h.whiteA hz hy hb hq).imp id (whiteA_sub le _)
  blackA hz hy hb hq := (h.blackA hz hy hb hq).imp (blackA_sub le _) id
  new hz hy hb hq := (le _).qw _ (h.new hz hy hb hq)
  blackT hz hx hy hq := (h.blackT hz hx hy hq).imp (answerA_sub le _) (blackT_sub le)
  whiteT hz hx hy hq := (h.whiteT hz hx hy hq).imp id (whiteT_sub le)

/-- Who claims less passes, too. -/
theorem Claims.At.less (h : C.At D m) (le : C'.LeAt C m) : C'.At D m where
  whiteQ hz hb hq := h.whiteQ hz hb (le.qw _ hq)
  blackQ hz hb ne hq := h.blackQ hz hb ne (le.qb _ hq)
  gone hz hb hq := h.gone hz hb (le.qb _ hq)
  whiteA hz hy hb hq := h.whiteA hz hy hb (le.aw _ hq)
  blackA hz hy hb hq := h.blackA hz hy hb (le.ab _ hq)
  new hz hy hb hq := h.new hz hy hb (le.new _ hq)
  blackT hz hx hy hq := h.blackT hz hx hy (le.tb _ hq)
  whiteT hz hx hy hq := h.whiteT hz hx hy (le.tw _ hq)

/-- Two claims that pass, pass together. -/
theorem Claims.At.or (h : C.At D m) (h' : C'.At D m) : (C.or C').At D m where
  whiteQ hz hb hq := by simp only [Claims.or, mem_or, Bool.or_eq_true] at hq; exact hq.elim (h.whiteQ hz hb) (h'.whiteQ hz hb)
  blackQ hz hb ne hq := by simp only [Claims.or, mem_or, Bool.or_eq_true] at hq; exact hq.elim (h.blackQ hz hb ne) (h'.blackQ hz hb ne)
  gone hz hb hq := by simp only [Claims.or, mem_or, Bool.or_eq_true] at hq; exact hq.elim (h.gone hz hb) (h'.gone hz hb)
  whiteA hz hy hb hq := by simp only [Claims.or, mem_or, Bool.or_eq_true] at hq; exact hq.elim (h.whiteA hz hy hb) (h'.whiteA hz hy hb)
  blackA hz hy hb hq := by simp only [Claims.or, mem_or, Bool.or_eq_true] at hq; exact hq.elim (h.blackA hz hy hb) (h'.blackA hz hy hb)
  new hz hy hb hq := by simp only [Claims.or, mem_or, Bool.or_eq_true] at hq; exact hq.elim (h.new hz hy hb) (h'.new hz hy hb)
  blackT hz hx hy hq := by simp only [Claims.or, mem_or, Bool.or_eq_true] at hq; exact hq.elim (h.blackT hz hx hy) (h'.blackT hz hx hy)
  whiteT hz hx hy hq := by simp only [Claims.or, mem_or, Bool.or_eq_true] at hq; exact hq.elim (h.whiteT hz hx hy) (h'.whiteT hz hx hy)

/-- **Claims that were checked with other claims may join them.** -/
theorem Claims.Keeps.join (h : C.Keeps) (h' : ∀ m, D.At (C.or D) m) : (C.or D).Keeps :=
  Claims.keeps_of_at fun m => ((h.at m).mono Claims.le_or_left).or (h' m)

end

end Solve
