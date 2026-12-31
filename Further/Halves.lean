import Further.Read
import Solver.Place

/-!
# A draw in two halves

One run through a list shows that White doesn't win. With the colors swapped, another one shows that Black doesn't win. Together that's a draw.
-/

open Solve

/-- White's first half: the formation as a scene, White to move. -/
def Claim.scene : Claim → Scene
  | (w, b, h) => sceneOf (if h.val < 2 then e1 else d1) (if h.val = 0 ∨ h.val = 3 then g1 else b1) (if h.val < 2 then e8 else d8) w b
/-- The same with the colors swapped. -/
def Claim.swapped : Claim → Scene
  | (w, b, h) => flipOf (if h.val < 2 then e1 else d1) (if h.val = 0 ∨ h.val = 3 then g1 else b1) (if h.val < 2 then e8 else d8) w b

/-- Do these scenes show the formations? -/
def Claim.shown (l : List Claim) : Bool := l.all fun (c : Claim) => decide (c.scene.position .white = c.pos) && decide ((c.swapped.position .black).flip = c.pos)

/-- **Theorem 17.** Two runs, one for each side: all of these formations are draws. -/
theorem drawn_of_runs {t u : String} {l : List Claim} (white : Shelf.holds t (l.map fun (c : Claim) => (c.scene, .white)) = true)
    (black : Shelf.holds u (l.map fun (c : Claim) => (c.swapped, .black)) = true) (shown : Claim.shown l = true) : ∀ c ∈ l, Drawn c.pos := by
  intro c hc
  have e := List.all_eq_true.1 shown c hc
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at e
  exact Shelf.drawn_of white black (List.mem_map.2 ⟨c, hc, rfl⟩) (List.mem_map.2 ⟨c, hc, rfl⟩) e.1 e.2

