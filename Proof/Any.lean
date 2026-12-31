import Proof.Load

/-!
# Any single position

What a search has to deliver for one position, and what follows once Lean has checked it:

* one text for a win: `forces_of_text`
* one text for each side for a draw: `drawn_of_texts`

The position can be any position of chess, with any men, and either side may be to move.
-/

/-- Where the book's lines begin: with the position itself, or with everything the other side can play there. -/
def firstLines (c : Side) (p : Position) : Array Nat := if p.turn = c then #[name p.room p] else (p.moves.map (name p.room)).toArray

/-- The text proves that `c` wins `p` in `n + 1` moves at most. -/
def provesWin (c : Side) (n : Nat) (text : String) (p : Position) : Bool :=
  let b := Book.load c p.room (firstLines c p) text
  b.allWin && decide (b.side = c) &&
    if p.turn = c then b.hasWithin (n + 1) p else !p.moves.isEmpty && p.moves.all (b.hasWithin (n + 1))

/-- The text proves that `c` doesn't lose `p`. -/
def provesHold (c : Side) (text : String) (p : Position) : Bool :=
  let b := Book.load c p.room (firstLines c p) text
  b.allHold && decide (b.side = c) && if p.turn = c then b.has p else p.moves.all b.has

theorem forces_of_text {c : Side} {n : Nat} {text : String} {p : Position} (h : provesWin c n text p = true) : Forces c (2 * n + 2) p := by
  simp only [provesWin, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ok, side⟩, h⟩ := h
  split at h
  · have f := Book.forces ok h
    rw [side] at f; exact f.succ
  · rename_i t
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
    refine Or.inr (Or.inr ⟨t, fun e => ?_, fun q hq => ?_⟩)
    · have e : p.moves = [] := e
      simp [e] at h
    · have f := Book.forces ok (h.2 q hq)
      rwa [side] at f

theorem not_lost_of_text {c : Side} {text : String} {p : Position} (h : provesHold c text p = true) : ¬ Wins c.other p := by
  simp only [provesHold, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ok, side⟩, h⟩ := h
  split at h
  · have f := Book.not_lost ok h
    rwa [side] at f
  · rename_i t
    simp only [List.all_eq_true] at h
    have next : ∀ q ∈ p.moves, ¬ Wins c.other q := fun q hq => by
      have f := Book.not_lost ok (h q hq)
      rwa [side] at f
    have t : p.turn = c.other := Side.eq_other_of_ne t
    rintro ⟨n, f⟩
    induction n with
    | zero => exact f.1 t
    | succ n ih =>
      rcases f with f | ⟨_, q, hq, f⟩ | ⟨no, _⟩
      · exact ih f
      · exact next q hq ⟨n, f⟩
      · exact no t

/-- A text for White and one for Black prove a draw. -/
theorem drawn_of_texts {white black : String} {p : Position} (w : provesHold .white white p = true) (b : provesHold .black black p = true) : Drawn p :=
  ⟨not_lost_of_text b, not_lost_of_text w⟩
