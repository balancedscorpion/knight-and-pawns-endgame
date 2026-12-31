import AnyFiles.A27
import AnyFiles.B29
import AnyFiles.C24
import AnyFiles.D25
import AnyFiles.Wins.AcAbh
import AnyFiles.Wins.AcBch
import AnyFiles.Wins.AdBch
import AnyFiles.Wins.CdAbh
import AnyFiles.Wins.CdAgh
import AnyFiles.Wins.CeAbh
import AnyFiles.Wins.CeAgh
import AnyFiles.Wins.CfAbh
import AnyFiles.Wins.DeAbh
import AnyFiles.Draws.AcAbh
import AnyFiles.Draws.AcBch
import AnyFiles.Draws.CeAdh
import AnyFiles.Examples

/-!
# Pawns on any files

White has a king, a knight and two pawns, Black a king and at most three pawns. The pawns stand on any files, White's on rank 2 and Black's on rank 7.
The kings stand on e1 and e8, the knight on g1 or b1. White is to move, and the 50-move rule is played.

Every one of these positions is settled here: White wins, or it's a draw (`any_files`). There are 2,604 formations of the pawns, and two places for the knight.
Five of the 5,208 are draws.
-/

open AnyFiles Solve

/-- What the solver was asked. Each batch is in a file of its own in `AnyFiles/`. -/
def batches : List Batch :=
  [ac1, ad1, bd1, bg1, be1, ag1, bf1, ah1, cf1, ad2, ab1, cd1, ab2, af1, be2, bc1,
   bc2, bf2, bc3, ae1, bg2, bd2, ae2, be3, cd2, cd3, de1, ce1, cd4, af2, ac2, de2,
   de3, bd3, ce2, ad3, ae3, ab3, ce3, bc4, cf2, ab4, ag2, ab5, ah2, de4, bf3, ac3,
   bd4, bd5, ac4, ce4, be4, ad4, bf4, cd5, ab6, af3, de5, bc5, cf3, ae4, ag3, ah3,
   ad5, ac5, ab7, be5, ac6, bd6, ae5, bd7, af4, ac7, bf5, ab8, bc6, ad6, ae6, de6,
   ce5, ce6, cd6, bd8, cd7, cd8, ae7, be6, ad7, cf4, ac8, cf5, ce7, ac9, bd9, cd9,
   cd10, de7, bc7, ad8, ac10, ad9, ce8, de8, cd11]

/-- It found all of it. -/
theorem batches_ok : ∀ B ∈ batches, B.ok 2 = true :=
  List.forall_mem_cons.2 ⟨ac1_ok, List.forall_mem_cons.2 ⟨ad1_ok, List.forall_mem_cons.2 ⟨bd1_ok, List.forall_mem_cons.2 ⟨bg1_ok, List.forall_mem_cons.2 ⟨be1_ok, List.forall_mem_cons.2 ⟨ag1_ok, List.forall_mem_cons.2 ⟨bf1_ok, List.forall_mem_cons.2 ⟨ah1_ok, List.forall_mem_cons.2 ⟨cf1_ok, List.forall_mem_cons.2 ⟨ad2_ok, List.forall_mem_cons.2 ⟨ab1_ok, List.forall_mem_cons.2 ⟨cd1_ok, List.forall_mem_cons.2 ⟨ab2_ok, List.forall_mem_cons.2 ⟨af1_ok, List.forall_mem_cons.2 ⟨be2_ok, List.forall_mem_cons.2 ⟨bc1_ok, List.forall_mem_cons.2 ⟨bc2_ok, List.forall_mem_cons.2 ⟨bf2_ok, List.forall_mem_cons.2 ⟨bc3_ok, List.forall_mem_cons.2 ⟨ae1_ok, List.forall_mem_cons.2 ⟨bg2_ok, List.forall_mem_cons.2 ⟨bd2_ok, List.forall_mem_cons.2 ⟨ae2_ok, List.forall_mem_cons.2 ⟨be3_ok, List.forall_mem_cons.2 ⟨cd2_ok, List.forall_mem_cons.2 ⟨cd3_ok, List.forall_mem_cons.2 ⟨de1_ok, List.forall_mem_cons.2 ⟨ce1_ok, List.forall_mem_cons.2 ⟨cd4_ok, List.forall_mem_cons.2 ⟨af2_ok, List.forall_mem_cons.2 ⟨ac2_ok, List.forall_mem_cons.2 ⟨de2_ok, List.forall_mem_cons.2 ⟨de3_ok, List.forall_mem_cons.2 ⟨bd3_ok, List.forall_mem_cons.2 ⟨ce2_ok, List.forall_mem_cons.2 ⟨ad3_ok, List.forall_mem_cons.2 ⟨ae3_ok, List.forall_mem_cons.2 ⟨ab3_ok, List.forall_mem_cons.2 ⟨ce3_ok, List.forall_mem_cons.2 ⟨bc4_ok, List.forall_mem_cons.2 ⟨cf2_ok, List.forall_mem_cons.2 ⟨ab4_ok, List.forall_mem_cons.2 ⟨ag2_ok, List.forall_mem_cons.2 ⟨ab5_ok, List.forall_mem_cons.2 ⟨ah2_ok, List.forall_mem_cons.2 ⟨de4_ok, List.forall_mem_cons.2 ⟨bf3_ok, List.forall_mem_cons.2 ⟨ac3_ok, List.forall_mem_cons.2 ⟨bd4_ok, List.forall_mem_cons.2 ⟨bd5_ok, List.forall_mem_cons.2 ⟨ac4_ok, List.forall_mem_cons.2 ⟨ce4_ok, List.forall_mem_cons.2 ⟨be4_ok, List.forall_mem_cons.2 ⟨ad4_ok, List.forall_mem_cons.2 ⟨bf4_ok, List.forall_mem_cons.2 ⟨cd5_ok, List.forall_mem_cons.2 ⟨ab6_ok, List.forall_mem_cons.2 ⟨af3_ok, List.forall_mem_cons.2 ⟨de5_ok, List.forall_mem_cons.2 ⟨bc5_ok, List.forall_mem_cons.2 ⟨cf3_ok, List.forall_mem_cons.2 ⟨ae4_ok, List.forall_mem_cons.2 ⟨ag3_ok, List.forall_mem_cons.2 ⟨ah3_ok, List.forall_mem_cons.2 ⟨ad5_ok, List.forall_mem_cons.2 ⟨ac5_ok, List.forall_mem_cons.2 ⟨ab7_ok, List.forall_mem_cons.2 ⟨be5_ok, List.forall_mem_cons.2 ⟨ac6_ok, List.forall_mem_cons.2 ⟨bd6_ok, List.forall_mem_cons.2 ⟨ae5_ok, List.forall_mem_cons.2 ⟨bd7_ok, List.forall_mem_cons.2 ⟨af4_ok, List.forall_mem_cons.2 ⟨ac7_ok, List.forall_mem_cons.2 ⟨bf5_ok, List.forall_mem_cons.2 ⟨ab8_ok, List.forall_mem_cons.2 ⟨bc6_ok, List.forall_mem_cons.2 ⟨ad6_ok, List.forall_mem_cons.2 ⟨ae6_ok, List.forall_mem_cons.2 ⟨de6_ok, List.forall_mem_cons.2 ⟨ce5_ok, List.forall_mem_cons.2 ⟨ce6_ok, List.forall_mem_cons.2 ⟨cd6_ok, List.forall_mem_cons.2 ⟨bd8_ok, List.forall_mem_cons.2 ⟨cd7_ok, List.forall_mem_cons.2 ⟨cd8_ok, List.forall_mem_cons.2 ⟨ae7_ok, List.forall_mem_cons.2 ⟨be6_ok, List.forall_mem_cons.2 ⟨ad7_ok, List.forall_mem_cons.2 ⟨cf4_ok, List.forall_mem_cons.2 ⟨ac8_ok, List.forall_mem_cons.2 ⟨cf5_ok, List.forall_mem_cons.2 ⟨ce7_ok, List.forall_mem_cons.2 ⟨ac9_ok, List.forall_mem_cons.2 ⟨bd9_ok, List.forall_mem_cons.2 ⟨cd9_ok, List.forall_mem_cons.2 ⟨cd10_ok, List.forall_mem_cons.2 ⟨de7_ok, List.forall_mem_cons.2 ⟨bc7_ok, List.forall_mem_cons.2 ⟨ad8_ok, List.forall_mem_cons.2 ⟨ac10_ok, List.forall_mem_cons.2 ⟨ad9_ok, List.forall_mem_cons.2 ⟨ce8_ok, List.forall_mem_cons.2 ⟨de8_ok, List.forall_mem_cons.2 ⟨cd11_ok, fun _ h => (List.not_mem_nil h).elim⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- Where the solver alone finds nothing, there is a list of White's moves. Each is in a file of its own in `AnyFiles/Wins/`. -/
def listed : List Batch :=
  [list_ac_abh, list_ac_bch, list_ad_bch, list_cd_abh, list_cd_agh, list_ce_abh, list_ce_agh, list_cf_abh, list_de_abh]

theorem listed_won : ∀ B ∈ listed, ∀ c ∈ B.claims, c.Won :=
  List.forall_mem_cons.2 ⟨list_ac_abh_won, List.forall_mem_cons.2 ⟨list_ac_bch_won, List.forall_mem_cons.2 ⟨list_ad_bch_won, List.forall_mem_cons.2 ⟨list_cd_abh_won, List.forall_mem_cons.2 ⟨list_cd_agh_won, List.forall_mem_cons.2 ⟨list_ce_abh_won, List.forall_mem_cons.2 ⟨list_ce_agh_won, List.forall_mem_cons.2 ⟨list_cf_abh_won, List.forall_mem_cons.2 ⟨list_de_abh_won, fun _ h => (List.not_mem_nil h).elim⟩⟩⟩⟩⟩⟩⟩⟩⟩

def claims : List Claim := (batches ++ listed).flatMap Batch.claims

theorem claims_won : ∀ c ∈ claims, c.Won := by
  intro c hc
  obtain ⟨B, hB, hc⟩ := List.mem_flatMap.1 hc
  rcases List.mem_append.1 hB with hB | hB
  · exact B.won 2 (batches_ok B hB) c hc
  · exact listed_won B hB c hc

/-- The draws. Each row of pawns is in a file of its own in `AnyFiles/Draws/`. -/
def drawn : List Claim := draw_ac_abh ++ draw_ac_bch ++ draw_ce_adh

theorem all_drawn : ∀ c ∈ drawn, Drawn c.pos := by
  intro c hc
  simp only [drawn, List.mem_append] at hc
  rcases hc with (h | h) | h
  · exact draw_ac_abh_drawn _ h
  · exact draw_ac_bch_drawn _ h
  · exact draw_ce_adh_drawn _ h

/-- No formation is missing: each is among the claims, itself or its mirror image, or it's one of the draws. -/
theorem nothing_missing : complete claims drawsG1 drawsB1 = true := by native_decide
/-- And there is a proof for each of the draws. -/
theorem draws_covered : covered drawn drawsG1 drawsB1 = true := by native_decide

/-- **Pawns on any files.** `w` are the files of White's two pawns, `b` the files of Black's pawns, three at most (0 is the a-file, 7 the h-file).
Every formation has its result: with the knight on g1, the three in `drawsG1` are draws, and with the knight on b1 the two in `drawsB1`.
White wins all the others, although the 50-move rule is played. -/
theorem any_files {w b : List (Fin 8)} (hw : w.Sublist (List.finRange 8)) (two : w.length = 2) (hb : b.Sublist (List.finRange 8)) (three : b.length ≤ 3) :
    (if (w, b) ∈ drawsG1 then Drawn (home g1 w b) else Wins .white (⟨home g1 w b, 0⟩ : Clocked)) ∧
    (if (w, b) ∈ drawsB1 then Drawn (home b1 w b) else Wins .white (⟨home b1 w b, 0⟩ : Clocked)) :=
  verdicts claims_won all_drawn nothing_missing draws_covered hw two hb three

/-- What is in the two lists, as pictures: the five draws. -/
theorem the_five_draws :
    drawsG1.map (fun f => home g1 f.1 f.2) =
      [ .ofRows .white ["....k...", "pp.....p", "........", "........", "........", "........", "P.P.....", "....K.N."],
        .ofRows .white ["....k...", ".pp....p", "........", "........", "........", "........", "P.P.....", "....K.N."],
        .ofRows .white ["....k...", "p...p..p", "........", "........", "........", "........", "...P.P..", "....K.N."] ] ∧
    drawsB1.map (fun f => home b1 f.1 f.2) =
      [ .ofRows .white ["....k...", "p..p...p", "........", "........", "........", "........", "..P.P...", ".N..K..."],
        .ofRows .white ["....k...", "p.....pp", "........", "........", "........", "........", ".....P.P", ".N..K..."] ] := by native_decide

/-- Those are draws, whatever either side tries. -/
theorem five_draws : (∀ f ∈ drawsG1, Drawn (home g1 f.1 f.2)) ∧ (∀ f ∈ drawsB1, Drawn (home b1 f.1 f.2)) :=
  ⟨fun (w, b) h => (drawn_of_covered all_drawn draws_covered).1 w b h, fun (w, b) h => (drawn_of_covered all_drawn draws_covered).2 w b h⟩

theorem draws_are_wide : (∀ f ∈ drawsG1, ∃ x ∈ f.2, ∃ y ∈ f.2, y.val + 5 < x.val) ∧ (∀ f ∈ drawsB1, ∃ x ∈ f.2, ∃ y ∈ f.2, y.val + 5 < x.val) := by native_decide

/-- **Six neighboring files.** If Black's pawns stand within six neighboring files, White wins, whatever the files of his own two pawns. -/
theorem six_files {w b : List (Fin 8)} (hw : w.Sublist (List.finRange 8)) (two : w.length = 2) (hb : b.Sublist (List.finRange 8)) (three : b.length ≤ 3)
    (near : ∀ x ∈ b, ∀ y ∈ b, x.val ≤ y.val + 5) : Wins .white (⟨home g1 w b, 0⟩ : Clocked) ∧ Wins .white (⟨home b1 w b, 0⟩ : Clocked) := by
  have all := any_files hw two hb three
  have noG : (w, b) ∉ drawsG1 := fun h => by
    obtain ⟨x, hx, y, hy, lt⟩ := draws_are_wide.1 _ h
    exact absurd (near x hx y hy) (by omega)
  have noB : (w, b) ∉ drawsB1 := fun h => by
    obtain ⟨x, hx, y, hy, lt⟩ := draws_are_wide.2 _ h
    exact absurd (near x hx y hy) (by omega)
  rw [ite_eq_right noG, ite_eq_right noB] at all
  exact all

/-- **At most two black pawns.** Then White wins without any exception. -/
theorem two_black_pawns {w b : List (Fin 8)} (hw : w.Sublist (List.finRange 8)) (two : w.length = 2) (hb : b.Sublist (List.finRange 8)) (less : b.length ≤ 2) :
    Wins .white (⟨home g1 w b, 0⟩ : Clocked) ∧ Wins .white (⟨home b1 w b, 0⟩ : Clocked) := by
  have three : (∀ f ∈ drawsG1, f.2.length = 3) ∧ (∀ f ∈ drawsB1, f.2.length = 3) := by native_decide
  have all := any_files hw two hb (by omega)
  rw [ite_eq_right fun h => by have := three.1 _ h; simp only at this; omega, ite_eq_right fun h => by have := three.2 _ h; simp only at this; omega] at all
  exact all

/-- What `home` means, for Level 9: White's pawns on the files 3 and 4 (d and e), Black's on 2, 3 and 4 (c, d and e). -/
theorem level9_at_home : home g1 [3, 4] [2, 3, 4] = .ofRows .white
  [ "....k...",
    "..ppp...",
    "........",
    "........",
    "........",
    "........",
    "...PP...",
    "....K.N." ] := by decide

/-- Level 9 is one of them. So White wins it with the 50-move rule, too. -/
theorem level9_with_the_clock : Wins .white (⟨home g1 [3, 4] [2, 3, 4], 0⟩ : Clocked) :=
  (six_files (by decide) (by decide) (by decide) (by decide) (by decide)).1

/-- The same without the 50-move rule: what White can force with it, he can force without it. -/
theorem any_files_without_the_clock {w b : List (Fin 8)} (hw : w.Sublist (List.finRange 8)) (two : w.length = 2) (hb : b.Sublist (List.finRange 8)) (three : b.length ≤ 3) :
    (if (w, b) ∈ drawsG1 then Drawn (home g1 w b) else Wins .white (home g1 w b)) ∧ (if (w, b) ∈ drawsB1 then Drawn (home b1 w b) else Wins .white (home b1 w b)) := by
  have all := any_files hw two hb three
  constructor
  · by_cases m : (w, b) ∈ drawsG1
    · rw [ite_eq_left m] at all ⊢; exact all.1
    · rw [ite_eq_right m] at all ⊢; exact Clocked.wins (p := ⟨home g1 w b, 0⟩) all.1
  · by_cases m : (w, b) ∈ drawsB1
    · rw [ite_eq_left m] at all ⊢; exact all.2
    · rw [ite_eq_right m] at all ⊢; exact Clocked.wins (p := ⟨home b1 w b, 0⟩) all.2

/-- With the 50-move rule the draws are still draws: neither side can force checkmate. -/
theorem draws_with_the_clock : (∀ f ∈ drawsG1, Drawn (⟨home g1 f.1 f.2, 0⟩ : Clocked)) ∧ (∀ f ∈ drawsB1, Drawn (⟨home b1 f.1 f.2, 0⟩ : Clocked)) :=
  ⟨fun f h => Clocked.drawn (five_draws.1 f h), fun f h => Clocked.drawn (five_draws.2 f h)⟩
