/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CheeseCutM
import Mathlib.Tactic.Common
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Definition Sanity and Hypothesis-Satisfiability / Binder-Inhabitation Checks for `CheeseCutM`

Named theorems only (no `example`), zero `sorry`, zero `native_decide`, standard axioms only.
Covers:
* Hypothesis-satisfiability / binder-inhabitation witnesses (`*_nonvacuous`) for every quantified
  compared theorem in `Challenge.lean` (including `theoremM_all_n_unconditional`,
  `barany_frankl_plus_two_refuted_all_n_unconditional`, `maxCutCount_eq_F_3_to_32`,
  `theorem_A_upper_bound_ge_33`, `barany_frankl_lower_bound`,
  `theoremU_bound_all_ge_2`, and `prop_V_arr_verify_sound`).
* Affirmative and negative definition calibration tests for every value and predicate
  definition on the Trusted Definition Surface of `Challenge.lean`.
-/

@[expose] public section

namespace CheeseCutM

noncomputable section

open Finset

/-! ## Helper for `ArrVerifyPass 701` -/

def cfg701 : ArrVerifyCfg :=
  ⟨3 * rad 701, fun _ => 0, fun _ => 1400, 1400, 1400⟩

def cfgSmall : ArrVerifyCfg :=
  ⟨1, fun _ => 0, fun _ => 0, 1, 0⟩

private lemma rad_701_lt : rad 701 < 0.0204862 := by
  have hsq : (rad 701) ^ 2 < (0.0204862 : ℝ) ^ 2 := by
    rw [rad_sq, div_lt_iff₀ (by positivity)]
    norm_num
  nlinarith [rad_pos 701]

private lemma isFullHp_701_zero {u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hcone : u + 2 * w ≤ 3 * rad 701) (k : Fin 3) :
    isFullHp k 701 0 (u, w) := by
  have hr := rad_701_lt
  fin_cases k <;> simp only [isFullHp, evalForm, hpForm, cap] <;> norm_num <;> linarith

private lemma T2_mono_int_s {a b : ℤ} (h : a ≤ b) : T2 a ≤ T2 b := by
  unfold T2
  split_ifs with ha hb
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · omega
  · apply Nat.div_le_div_right; apply Nat.pow_le_pow_left; omega

private lemma T2_le_btPair_of_isFull {k : Fin 3} {p : ℝ × ℝ}
    (h0 : isFullHp k 701 0 p) {S : ℕ} (hS : S ≤ 1400) (hfull : isFullHp k 701 S p) :
    T2 ((S : ℤ) + 1) ≤ btPair k 701 cfg701 p := by
  classical
  unfold btPair
  simp only [cfg701, h0, ↓reduceIte]
  have hmem : S ∈ (Finset.Icc 0 1400).filter (fun S => isFullHp k 701 S p) :=
    Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.zero_le _, hS⟩, hfull⟩
  have hle : S ≤ lastFull k 701 0 1400 p := Finset.le_sup (f := id) hmem
  exact le_trans (T2_mono_int_s (by omega)) (le_max_left _ _)

private lemma Gtrunc_le_btPair_of_le {k : Fin 3} {p : ℝ × ℝ}
    (h0 : isFullHp k 701 0 p) {S : ℕ} (hS : S ≤ 1400) :
    Gtrunc k 701 1400 S p ≤ btPair k 701 cfg701 p := by
  classical
  unfold btPair
  simp only [cfg701, h0, ↓reduceIte]
  set Sk := lastFull k 701 0 1400 p
  by_cases hle : S ≤ Sk
  · have h1 : Gtrunc k 701 1400 S p ≤ T2 ((S : ℤ) + 1) := Nat.sub_le _ _
    exact le_trans h1 (le_trans (T2_mono_int_s (by omega)) (le_max_left _ _))
  · have hmem : S ∈ Finset.Ioc Sk (min 1400 (Sk + 1 + 1400)) :=
      Finset.mem_Ioc.2 ⟨by omega, le_min hS (by omega)⟩
    exact le_trans (Finset.le_sup (f := fun S => Gtrunc k 701 1400 S p) hmem) (le_max_right _ _)

private lemma eval_hpForm_iff_Lval_pos {k : Fin 3} {u w : ℝ} {S L' : ℕ}
    (hL1 : 1 ≤ L') (hLcap : L' ≤ cap S) :
    (k = 0 → 0 < w → (0 < evalForm (hpForm 0 701 S L') (u, w) ↔
      L' ≤ Lval (x2 u w) (x3 u w) (gamma1 701 u w) S)) ∧
    (k = 1 → 0 < u + w → (0 < evalForm (hpForm 1 701 S L') (u, w) ↔
      L' ≤ Lval (x1 u w) (x3 u w) (gamma2 701 u w) S)) ∧
    (k = 2 → 0 < u → (0 < evalForm (hpForm 2 701 S L') (u, w) ↔
      L' ≤ Lval (x1 u w) (x2 u w) (gamma3 701 u w) S)) := by
  refine ⟨fun _ hw' => ?_, fun _ huw' => ?_, fun _ hu' => ?_⟩
  · have hd : x3 u w - x2 u w = w := by unfold x2 x3; ring
    have hlt : x2 u w < x3 u w := by linarith
    have hev : evalForm (hpForm 0 701 S L') (u, w) =
        3 * (gamma1 701 u w - x2 u w * (S : ℝ) - ((L' - 1 : ℕ) : ℝ) * w) := by
      simp only [evalForm, hpForm, gamma1, s1, x1, x2]; push_cast; ring
    rw [hev, Lval]; simp only [hlt, ↓reduceIte, le_min_iff]
    refine ⟨fun h => ⟨hLcap, ?_⟩, fun ⟨_, h⟩ => ?_⟩
    · have h1 : ((L' - 1 : ℕ) : ℝ) < (gamma1 701 u w - x2 u w * (S : ℝ)) / (x3 u w - x2 u w) := by
        rw [hd, lt_div_iff₀ hw']; linarith
      have h2 : L' - 1 < ⌈(gamma1 701 u w - x2 u w * (S : ℝ)) / (x3 u w - x2 u w)⌉₊ :=
        Nat.lt_ceil.2 h1
      omega
    · have h1 : L' - 1 < ⌈(gamma1 701 u w - x2 u w * (S : ℝ)) / (x3 u w - x2 u w)⌉₊ := by omega
      have h2 := Nat.lt_ceil.1 h1
      rw [hd, lt_div_iff₀ hw'] at h2
      linarith
  · have hd : x3 u w - x1 u w = u + w := by unfold x1 x3; ring
    have hlt : x1 u w < x3 u w := by linarith
    have hev : evalForm (hpForm 1 701 S L') (u, w) =
        3 * (gamma2 701 u w - x1 u w * (S : ℝ) - ((L' - 1 : ℕ) : ℝ) * (u + w)) := by
      simp only [evalForm, hpForm, gamma2, s2, x1, x2]; push_cast; ring
    rw [hev, Lval]; simp only [hlt, ↓reduceIte, le_min_iff]
    refine ⟨fun h => ⟨hLcap, ?_⟩, fun ⟨_, h⟩ => ?_⟩
    · have h1 : ((L' - 1 : ℕ) : ℝ) < (gamma2 701 u w - x1 u w * (S : ℝ)) / (x3 u w - x1 u w) := by
        rw [hd, lt_div_iff₀ huw']; linarith
      have h2 : L' - 1 < ⌈(gamma2 701 u w - x1 u w * (S : ℝ)) / (x3 u w - x1 u w)⌉₊ :=
        Nat.lt_ceil.2 h1
      omega
    · have h1 : L' - 1 < ⌈(gamma2 701 u w - x1 u w * (S : ℝ)) / (x3 u w - x1 u w)⌉₊ := by omega
      have h2 := Nat.lt_ceil.1 h1
      rw [hd, lt_div_iff₀ huw'] at h2
      linarith
  · have hd : x2 u w - x1 u w = u := by unfold x1 x2; ring
    have hlt : x1 u w < x2 u w := by linarith
    have hev : evalForm (hpForm 2 701 S L') (u, w) =
        3 * (gamma3 701 u w - x1 u w * (S : ℝ) - ((L' - 1 : ℕ) : ℝ) * u) := by
      simp only [evalForm, hpForm, gamma3, s3, x1, x3]; push_cast; ring
    rw [hev, Lval]; simp only [hlt, ↓reduceIte, le_min_iff]
    refine ⟨fun h => ⟨hLcap, ?_⟩, fun ⟨_, h⟩ => ?_⟩
    · have h1 : ((L' - 1 : ℕ) : ℝ) < (gamma3 701 u w - x1 u w * (S : ℝ)) / (x2 u w - x1 u w) := by
        rw [hd, lt_div_iff₀ hu']; linarith
      have h2 : L' - 1 < ⌈(gamma3 701 u w - x1 u w * (S : ℝ)) / (x2 u w - x1 u w)⌉₊ :=
        Nat.lt_ceil.2 h1
      omega
    · have h1 : L' - 1 < ⌈(gamma3 701 u w - x1 u w * (S : ℝ)) / (x2 u w - x1 u w)⌉₊ := by omega
      have h2 := Nat.lt_ceil.1 h1
      rw [hd, lt_div_iff₀ hu'] at h2
      linarith

private lemma Ltrunc_eq_of_iff {k : Fin 3} {p : ℝ × ℝ} {S L : ℕ}
    (hS : S ≤ 1400) (hLcap : L ≤ cap S)
    (hiff : ∀ L', 1 ≤ L' → L' ≤ cap S → (0 < evalForm (hpForm k 701 S L') p ↔ L' ≤ L)) :
    Ltrunc k 701 1400 S p = L := by
  classical
  unfold Ltrunc
  have hcap : cap S ≤ 1400 := by unfold cap; omega
  have hlo : max 1 (cap S - 1400) = 1 := by omega
  simp only [hlo]
  by_cases hL0 : L = 0
  · subst hL0
    have hneg : ¬ (0 < evalForm (hpForm k 701 S 1) p) := by
      rw [hiff 1 le_rfl (by unfold cap; omega)]; omega
    simp [hneg]
  · have hpos : 0 < evalForm (hpForm k 701 S 1) p := by
      rw [hiff 1 le_rfl (by unfold cap; omega)]; omega
    simp only [hpos, ↓reduceIte, Nat.sub_self, zero_add]
    have hfilt : (Finset.Icc 1 (cap S)).filter (fun L' => 0 < evalForm (hpForm k 701 S L') p) =
        Finset.Icc 1 L := by
      ext L'
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, (hiff L' h1 h2).1 h3⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, le_trans h2 hLcap⟩, (hiff L' h1 (le_trans h2 hLcap)).2 h2⟩
    rw [hfilt, Nat.card_Icc]
    omega

private lemma G1_le_btPair_701 {u w : ℝ} (hu : 0 ≤ u) (hw : 0 < w)
    (hcone : u + 2 * w ≤ 3 * rad 701) {S : ℕ} (hS : S ≤ 1400) :
    G1 701 u w S ≤ btPair 0 701 cfg701 (u, w) := by
  have hL : Ltrunc 0 701 1400 S (u, w) = Lval (x2 u w) (x3 u w) (gamma1 701 u w) S :=
    Ltrunc_eq_of_iff hS (Lval_le_cap _ _ _ _) (fun L' h1 h2 =>
      (eval_hpForm_iff_Lval_pos (k := 0) h1 h2).1 rfl hw)
  have hG : Gtrunc 0 701 1400 S (u, w) = G1 701 u w S := by
    unfold Gtrunc G1 Gval; rw [hL]
  rw [← hG]
  exact Gtrunc_le_btPair_of_le (isFullHp_701_zero hu hw.le hcone 0) hS

private lemma G2_le_btPair_701 {u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) (huw : 0 < u + w)
    (hcone : u + 2 * w ≤ 3 * rad 701) {S : ℕ} (hS : S ≤ 1400) :
    G2 701 u w S ≤ btPair 1 701 cfg701 (u, w) := by
  have hL : Ltrunc 1 701 1400 S (u, w) = Lval (x1 u w) (x3 u w) (gamma2 701 u w) S :=
    Ltrunc_eq_of_iff hS (Lval_le_cap _ _ _ _) (fun L' h1 h2 =>
      (eval_hpForm_iff_Lval_pos (k := 1) h1 h2).2.1 rfl huw)
  have hG : Gtrunc 1 701 1400 S (u, w) = G2 701 u w S := by
    unfold Gtrunc G2 Gval; rw [hL]
  rw [← hG]
  exact Gtrunc_le_btPair_of_le (isFullHp_701_zero hu hw hcone 1) hS

private lemma G3_le_btPair_701 {u w : ℝ} (hu : 0 < u) (hw : 0 ≤ w)
    (hcone : u + 2 * w ≤ 3 * rad 701) {S : ℕ} (hS : S ≤ 1400) :
    G3 701 u w S ≤ btPair 2 701 cfg701 (u, w) := by
  have hL : Ltrunc 2 701 1400 S (u, w) = Lval (x1 u w) (x2 u w) (gamma3 701 u w) S :=
    Ltrunc_eq_of_iff hS (Lval_le_cap _ _ _ _) (fun L' h1 h2 =>
      (eval_hpForm_iff_Lval_pos (k := 2) h1 h2).2.2 rfl hu)
  have hG : Gtrunc 2 701 1400 S (u, w) = G3 701 u w S := by
    unfold Gtrunc G3 Gval; rw [hL]
  rw [← hG]
  exact Gtrunc_le_btPair_of_le (isFullHp_701_zero hu.le hw hcone 2) hS

private lemma Gval_zero_of_large {p q g : ℝ} {S : ℕ}
    (h : g ≤ p * (S : ℝ)) : Gval p q g S = 0 := by
  have hL : Lval p q g S = 0 := by
    unfold Lval
    split_ifs with hlt hlt2
    · have hceil : ⌈(g - p * (S : ℝ)) / (q - p)⌉₊ = 0 := by
        apply Nat.ceil_eq_zero.2
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      simp [hceil]
    · linarith
    · rfl
  unfold Gval
  simp [hL]

private lemma B_le_btPair_701_interior {u w : ℝ} (hu : 0 < u) (hw : 0 < w)
    (hcone : u + 2 * w ≤ 3 * rad 701) :
    B1 701 u w ≤ btPair 0 701 cfg701 (u, w) ∧
    B2 701 u w ≤ btPair 1 701 cfg701 (u, w) ∧
    B3 701 u w ≤ btPair 2 701 cfg701 (u, w) := by
  have hr := rad_701_lt
  have hx1 : (0.29 : ℝ) < x1 u w := by unfold x1; linarith
  have hx2 : x1 u w < x2 u w := by unfold x1 x2; linarith
  have hx3 : x2 u w < x3 u w := by unfold x2 x3; linarith
  have hlarge : ∀ S : ℕ, 1400 < S →
      G1 701 u w S = 0 ∧ G2 701 u w S = 0 ∧ G3 701 u w S = 0 := by
    intro S hS
    have hSr : (1401 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    have hg1 : gamma1 701 u w ≤ x2 u w * (S : ℝ) := by
      unfold gamma1 s1 x1 x2; push_cast; nlinarith
    have hg2 : gamma2 701 u w ≤ x1 u w * (S : ℝ) := by
      unfold gamma2 s2 x1 x2; push_cast; nlinarith
    have hg3 : gamma3 701 u w ≤ x1 u w * (S : ℝ) := by
      unfold gamma3 s3 x1 x3; push_cast; nlinarith
    exact ⟨Gval_zero_of_large hg1, Gval_zero_of_large hg2, Gval_zero_of_large hg3⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold B1
    refine csSup_le ⟨G1 701 u w 0, 0, rfl⟩ ?_
    rintro m ⟨S, rfl⟩
    by_cases hS : S ≤ 1400
    · exact G1_le_btPair_701 hu.le hw hcone hS
    · rw [(hlarge S (by omega)).1]; exact Nat.zero_le _
  · unfold B2
    refine csSup_le ⟨G2 701 u w 0, 0, rfl⟩ ?_
    rintro m ⟨S, rfl⟩
    by_cases hS : S ≤ 1400
    · exact G2_le_btPair_701 hu.le hw.le (by linarith) hcone hS
    · rw [(hlarge S (by omega)).2.1]; exact Nat.zero_le _
  · unfold B3
    refine csSup_le ⟨G3 701 u w 0, 0, rfl⟩ ?_
    rintro m ⟨S, rfl⟩
    by_cases hS : S ≤ 1400
    · exact G3_le_btPair_701 hu hw.le hcone hS
    · rw [(hlarge S (by omega)).2.2]; exact Nat.zero_le _

private lemma T2_ge_sq_sub {m : ℤ} (hm : 1 ≤ m) :
    ((m + 1 : ℝ) ^ 2 - 1) / 4 ≤ (T2 m : ℝ) := by
  unfold T2
  have hneg : ¬ m ≤ 0 := by omega
  simp only [hneg, ↓reduceIte]
  have hmod : (m + 1).toNat ^ 2 % 4 ≤ 1 := by
    have h2 : (m + 1).toNat % 2 = 0 ∨ (m + 1).toNat % 2 = 1 := by omega
    rcases h2 with h | h
    · have : (m + 1).toNat ^ 2 % 4 = 0 := by
        have hk : (m + 1).toNat = 2 * ((m + 1).toNat / 2) := by omega
        rw [hk]; ring_nf; omega
      omega
    · have : (m + 1).toNat ^ 2 % 4 = 1 := by
        have hk : (m + 1).toNat = 2 * ((m + 1).toNat / 2) + 1 := by omega
        rw [hk]; ring_nf; omega
      omega
  have hnat : (m + 1).toNat ^ 2 - 1 ≤ 4 * ((m + 1).toNat ^ 2 / 4) := by omega
  have hcast : ((m + 1).toNat : ℝ) = (m : ℝ) + 1 := by
    have : ((m + 1).toNat : ℤ) = m + 1 := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have hreal : (((m + 1).toNat : ℝ) ^ 2 - 1) ≤ 4 * (((m + 1).toNat ^ 2 / 4 : ℕ) : ℝ) := by
    have h1 : (1 : ℕ) ≤ (m + 1).toNat ^ 2 := by
      have : 1 ≤ (m + 1).toNat := by omega
      nlinarith
    have hcast2 : (((m + 1).toNat ^ 2 - 1 : ℕ) : ℝ) ≤ (4 * ((m + 1).toNat ^ 2 / 4) : ℕ) := by
      exact_mod_cast hnat
    rw [Nat.cast_sub h1] at hcast2
    push_cast at hcast2
    linarith
  rw [hcast] at hreal
  linarith

private lemma edge_u0_701 {w : ℝ} (hw : 0 < w) (hw_hi : 2 * w ≤ 3 * rad 701) :
    D 701 ≤ btPair 0 701 cfg701 (0, w) + btPair 1 701 cfg701 (0, w) +
      btPair 2 701 cfg701 (0, w) := by
  have hr := rad_701_lt
  have hw_ub : w < 0.0308 := by linarith
  have hcone : (0 : ℝ) + 2 * w ≤ 3 * rad 701 := by linarith
  have hD : D 701 = 365752 := by decide
  have hx1_pos : 0 < x1 0 w := by unfold x1; linarith
  have hx12 : x1 0 w = x2 0 w := by unfold x1 x2; ring
  have hx23 : x2 0 w < x3 0 w := by unfold x2 x3; linarith
  have hs1 : s1 0 w = (2 + w) / 3 := by unfold s1 x1; ring
  have hs2 : s2 0 w = (2 + w) / 3 := by unfold s2 x2; ring
  have hs3 : s3 0 w = (2 - 2 * w) / 3 := by unfold s3 x3; ring
  set G1r : ℝ := 697 + 3 * 701 * w / (2 + w)
  set G3r : ℝ := 697 - 3 * 701 * w / (1 - w)
  have hGam1 : 2 * gamma1 701 0 w / s1 0 w = G1r := by
    have hpos : (0 : ℝ) < 2 + w := by linarith
    dsimp [G1r]; unfold gamma1; rw [hs1]; push_cast; field_simp; ring
  have hGam2 : 2 * gamma2 701 0 w / s2 0 w = G1r := by
    have hpos : (0 : ℝ) < 2 + w := by linarith
    dsimp [G1r]; unfold gamma2; rw [hs2]; push_cast; field_simp; ring
  set J1 : ℤ := ⌈G1r⌉
  set J3 : ℤ := ⌈G3r⌉
  have hG1_lo : (697 : ℝ) < G1r := by
    dsimp [G1r]; have : 0 < 3 * 701 * w / (2 + w) := div_pos (by linarith) (by linarith); linarith
  have hG1_hi : G1r < 730 := by
    dsimp [G1r]; rw [show (730 : ℝ) = 697 + 33 by norm_num]
    have : 3 * 701 * w / (2 + w) < 33 := by rw [div_lt_iff₀ (by linarith)]; linarith
    linarith
  have hG3_lo : (630 : ℝ) < G3r := by
    dsimp [G3r]
    have : 3 * 701 * w / (1 - w) < 67 := by rw [div_lt_iff₀ (by linarith)]; linarith
    linarith
  have hG3_hi : G3r < 697 := by
    dsimp [G3r]; have : 0 < 3 * 701 * w / (1 - w) := div_pos (by linarith) (by linarith); linarith
  have hJ1_ge : 698 ≤ J1 := by
    have : (697 : ℤ) < J1 := Int.lt_ceil.2 (by exact_mod_cast hG1_lo); omega
  have hJ1_le : J1 ≤ 730 := Int.ceil_le.2 (by exact_mod_cast hG1_hi.le)
  have hJ3_ge : 631 ≤ J3 := by
    have : (630 : ℤ) < J3 := Int.lt_ceil.2 (by exact_mod_cast hG3_lo); omega
  have hJ3_le : J3 ≤ 697 := Int.ceil_le.2 (by exact_mod_cast hG3_hi.le)
  -- `S3 = J3 - 1` is full for pair 2 (`k = 2`), giving `T2 J3 ≤ btPair 2`
  have hB3 : T2 J3 ≤ btPair 2 701 cfg701 (0, w) := by
    set S3 : ℕ := (J3 - 1).toNat
    have hS3_eq : (S3 : ℤ) + 1 = J3 := by omega
    have hS3_lt : (S3 : ℝ) < G3r := by
      have h1 : (J3 : ℝ) - 1 < G3r := by
        have := Int.ceil_lt_add_one G3r; linarith
      have h2 : (S3 : ℝ) = (J3 : ℝ) - 1 := by exact_mod_cast (by omega : (S3 : ℤ) = J3 - 1)
      linarith
    have hfull3 : isFullHp 2 701 S3 (0, w) := by
      simp only [isFullHp, evalForm, hpForm]
      have hcast : (S3 : ℝ) < 697 - 3 * 701 * w / (1 - w) := hS3_lt
      have hmul : (S3 : ℝ) * (1 - w) < 697 * (1 - w) - 3 * 701 * w := by
        have h1 : 3 * 701 * w / (1 - w) < 697 - (S3 : ℝ) := by linarith
        rw [div_lt_iff₀ (by linarith)] at h1; linarith
      push_cast; linarith
    have := T2_le_btPair_of_isFull (isFullHp_701_zero le_rfl hw.le hcone 2) (by omega) hfull3
    rwa [hS3_eq] at this
  -- `S1 = J1 - 1` is full for pairs 0 and 1, giving `T2 J1 ≤ btPair 0` and `T2 J1 ≤ btPair 1`
  have hB0_full : T2 J1 ≤ btPair 0 701 cfg701 (0, w) := by
    set S1 : ℕ := (J1 - 1).toNat
    have hS1_eq : (S1 : ℤ) + 1 = J1 := by omega
    have hS1_lt : (S1 : ℝ) < 2 * gamma1 701 0 w / (x2 0 w + x3 0 w) := by
      have hx23_s : x2 0 w + x3 0 w = s1 0 w := by unfold s1 x1 x2 x3; ring
      rw [hx23_s, hGam1]
      have h1 := Int.ceil_lt_add_one G1r
      have h2 : (S1 : ℝ) = (J1 : ℝ) - 1 := by exact_mod_cast (by omega : (S1 : ℤ) = J1 - 1)
      linarith
    have hfull := cor_P1_full_of_lt (by linarith) hx23.le hS1_lt
    have hG := G1_le_btPair_701 le_rfl hw hcone (S := S1) (by omega)
    unfold G1 at hG; rw [Gval_of_full hfull, hS1_eq] at hG; exact hG
  have hB1_full : T2 J1 ≤ btPair 1 701 cfg701 (0, w) := by
    set S1 : ℕ := (J1 - 1).toNat
    have hS1_eq : (S1 : ℤ) + 1 = J1 := by omega
    have hS1_lt : (S1 : ℝ) < 2 * gamma2 701 0 w / (x1 0 w + x3 0 w) := by
      have hx13_s : x1 0 w + x3 0 w = s2 0 w := by unfold s2 x1 x2 x3; ring
      rw [hx13_s, hGam2]
      have h1 := Int.ceil_lt_add_one G1r
      have h2 : (S1 : ℝ) = (J1 : ℝ) - 1 := by exact_mod_cast (by omega : (S1 : ℤ) = J1 - 1)
      linarith
    have hfull := cor_P1_full_of_lt hx1_pos (by linarith) hS1_lt
    have hG := G2_le_btPair_701 le_rfl hw.le (by linarith) hcone (S := S1) (by omega)
    unfold G2 at hG; rw [Gval_of_full hfull, hS1_eq] at hG; exact hG
  -- Quadratic lower bound at `S = J1.toNat`
  set z1 : ℝ := (s1 0 w / w) * ((J1 : ℝ) - G1r)
  have hB0_quad : (T2 (J1 + 1) : ℝ) - (z1 + 2) ^ 2 / 4 ≤ (btPair 0 701 cfg701 (0, w) : ℝ) := by
    have hq := cor_P1_quad_bound (g := gamma1 701 0 w) (by linarith) hx23 J1.toNat
    have hG : (G1 701 0 w J1.toNat : ℝ) ≤ (btPair 0 701 cfg701 (0, w) : ℝ) := by
      exact_mod_cast G1_le_btPair_701 le_rfl hw hcone (S := J1.toNat) (by omega)
    have hJeq : (J1.toNat : ℤ) = J1 := Int.toNat_of_nonneg (by omega)
    have hJeqr : (J1.toNat : ℝ) = (J1 : ℝ) := by exact_mod_cast hJeq
    have hx23_s : x2 0 w + x3 0 w = s1 0 w := by unfold s1 x1 x2 x3; ring
    have hdiff : x3 0 w - x2 0 w = w := by unfold x2 x3; ring
    rw [hJeq] at hq; dsimp only at hq
    rw [hx23_s, hdiff, hGam1, hJeqr] at hq
    unfold G1 at hG; linarith
  have hB1_quad : (T2 (J1 + 1) : ℝ) - (z1 + 2) ^ 2 / 4 ≤ (btPair 1 701 cfg701 (0, w) : ℝ) := by
    have hq := cor_P1_quad_bound (g := gamma2 701 0 w) hx1_pos (by rw [hx12]; exact hx23) J1.toNat
    have hG : (G2 701 0 w J1.toNat : ℝ) ≤ (btPair 1 701 cfg701 (0, w) : ℝ) := by
      exact_mod_cast G2_le_btPair_701 le_rfl hw.le (by linarith) hcone (S := J1.toNat) (by omega)
    have hJeq : (J1.toNat : ℤ) = J1 := Int.toNat_of_nonneg (by omega)
    have hJeqr : (J1.toNat : ℝ) = (J1 : ℝ) := by exact_mod_cast hJeq
    have hx13_s : x1 0 w + x3 0 w = s2 0 w := by unfold s2 x1 x2 x3; ring
    have hdiff : x3 0 w - x1 0 w = w := by unfold x1 x3; ring
    have hs12 : s2 0 w = s1 0 w := by rw [hs1, hs2]
    rw [hJeq] at hq; dsimp only at hq
    rw [hx13_s, hdiff, hGam2, hJeqr, hs12] at hq
    unfold G2 at hG; linarith
  -- Now finish via 2-way split on `2 * J1 + J3`:
  have hsumG : 2 * G1r + G3r = 2091 - 9 * 701 * w ^ 2 / ((2 + w) * (1 - w)) := by
    dsimp [G1r, G3r]
    have h1 : (2 + w : ℝ) ≠ 0 := by linarith
    have h2 : (1 - w : ℝ) ≠ 0 := by linarith
    field_simp; ring
  have hdiffG : G1r - G3r = 9 * 701 * w / ((2 + w) * (1 - w)) := by
    dsimp [G1r, G3r]
    have h1 : (2 + w : ℝ) ≠ 0 := by linarith
    have h2 : (1 - w : ℝ) ≠ 0 := by linarith
    field_simp; ring
  have hT1 := T2_ge_sq_sub (m := J1) (by omega)
  have hT3 := T2_ge_sq_sub (m := J3) (by omega)
  have hT1p : (((J1 : ℝ) + 2) ^ 2 - 1) / 4 ≤ (T2 (J1 + 1) : ℝ) := by
    have h := T2_ge_sq_sub (m := J1 + 1) (by omega)
    push_cast at h; linarith
  by_cases hsum : 2092 ≤ 2 * J1 + J3
  · -- Direct full-level bound: `2 * T2 J1 + T2 J3 ≥ 365752`
    by_cases hJ1_698 : J1 = 698
    · have hJ3_cases : J3 = 696 ∨ J3 = 697 := by omega
      rcases hJ3_cases with hJ3_eq | hJ3_eq
      · have hT : 365752 ≤ 2 * T2 698 + T2 696 := by decide
        rw [hJ1_698] at hB0_full hB1_full; rw [hJ3_eq] at hB3; rw [hD]; omega
      · have hT : 365752 ≤ 2 * T2 698 + T2 697 := by decide
        rw [hJ1_698] at hB0_full hB1_full; rw [hJ3_eq] at hB3; rw [hD]; omega
    · have hreal : (365752 : ℝ) ≤ 2 * (T2 J1 : ℝ) + (T2 J3 : ℝ) := by
        have hdiff : (2 : ℝ) ≤ (J1 : ℝ) - (J3 : ℝ) := by
          have : (2 : ℤ) ≤ J1 - J3 := by omega
          exact_mod_cast this
        have hsumr : (2092 : ℝ) ≤ 2 * (J1 : ℝ) + (J3 : ℝ) := by exact_mod_cast hsum
        have hid : 3 * (2 * ((J1 : ℝ) + 1) ^ 2 + ((J3 : ℝ) + 1) ^ 2) =
            (2 * (J1 : ℝ) + (J3 : ℝ) + 3) ^ 2 + 2 * ((J1 : ℝ) - (J3 : ℝ)) ^ 2 := by ring
        nlinarith only [hT1, hT3, hid, hsumr, hdiff]
      have hnat : 365752 ≤ 2 * T2 J1 + T2 J3 := by
        have : (365752 : ℝ) ≤ ((2 * T2 J1 + T2 J3 : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      rw [hD]; omega
  · -- `2 * J1 + J3 ≤ 2091`: quadratic lower bound holds across the entire edge `0 < w < 0.0308`
    set t : ℝ := 3 * 701 * w / (1 - w)
    have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
    have hE_eq : 9 * 701 * w ^ 2 / ((2 + w) * (1 - w)) = 3 * w / (2 + w) * t := by
      dsimp [t]
      have h1 : (2 + w : ℝ) ≠ 0 := by linarith
      have h2 : (1 - w : ℝ) ≠ 0 := by linarith
      field_simp; ring
    have hE_ub : 9 * 701 * w ^ 2 / ((2 + w) * (1 - w)) ≤ 0.0462 * t := by
      rw [hE_eq]
      have hfrac : 3 * w / (2 + w) ≤ 0.0462 := by rw [div_le_iff₀ (by linarith)]; linarith
      exact mul_le_mul_of_nonneg_right hfrac ht_pos.le
    have hD_eq : 9 * 701 * w / ((2 + w) * (1 - w)) = 3 / (2 + w) * t := by
      dsimp [t]
      have h1 : (2 + w : ℝ) ≠ 0 := by linarith
      have h2 : (1 - w : ℝ) ≠ 0 := by linarith
      field_simp; ring
    have hD_lb : 1.477 * t ≤ 9 * 701 * w / ((2 + w) * (1 - w)) := by
      rw [hD_eq]
      have hfrac : (1.477 : ℝ) ≤ 3 / (2 + w) := by rw [le_div_iff₀ (by linarith)]; linarith
      exact mul_le_mul_of_nonneg_right hfrac ht_pos.le
    have hz1_nn : 0 ≤ z1 := mul_nonneg (div_nonneg (by rw [hs1]; linarith) hw.le)
      (sub_nonneg.2 (Int.le_ceil G1r))
    have hz1_ub : z1 ≤ t / 2 := by
      have hJ3_ge_G3 : 0 ≤ (J3 : ℝ) - G3r := sub_nonneg.2 (Int.le_ceil G3r)
      have hJ_sum_le : (2 * (J1 : ℝ) + (J3 : ℝ)) ≤ 2091 := by
        have : 2 * J1 + J3 ≤ 2091 := by omega
        exact_mod_cast this
      have h2diff : 2 * ((J1 : ℝ) - G1r) ≤ 9 * 701 * w ^ 2 / ((2 + w) * (1 - w)) := by linarith
      dsimp [z1, t]; rw [hs1]
      have hstep : (2 + w) / 3 / w * ((J1 : ℝ) - G1r) ≤
          (2 + w) / 3 / w * (9 * 701 * w ^ 2 / ((2 + w) * (1 - w)) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hsimp : (2 + w) / 3 / w * (9 * 701 * w ^ 2 / ((2 + w) * (1 - w)) / 2) =
          3 * 701 * w / (1 - w) / 2 := by
        have hwne : w ≠ 0 := ne_of_gt hw
        have h2w : (2 + w : ℝ) ≠ 0 := by linarith
        have h1w : (1 - w : ℝ) ≠ 0 := by linarith
        field_simp; ring
      linarith
    have hsum_lb : 2096 - 0.0462 * t ≤ 2 * (J1 : ℝ) + (J3 : ℝ) + 5 := by
      have h1 : G1r ≤ (J1 : ℝ) := Int.le_ceil G1r
      have h3 : G3r ≤ (J3 : ℝ) := Int.le_ceil G3r
      linarith
    have hdiff_lb : 1.477 * t ≤ (J1 : ℝ) + 1 - (J3 : ℝ) := by
      have h1 : G1r ≤ (J1 : ℝ) := Int.le_ceil G1r
      have h3 : (J3 : ℝ) < G3r + 1 := Int.ceil_lt_add_one G3r
      linarith
    have hreal : (365752 : ℝ) ≤
        2 * ((T2 (J1 + 1) : ℝ) - (z1 + 2) ^ 2 / 4) + (T2 J3 : ℝ) := by
      have hid : 3 * (2 * ((J1 : ℝ) + 2) ^ 2 + ((J3 : ℝ) + 1) ^ 2) =
          (2 * (J1 : ℝ) + (J3 : ℝ) + 5) ^ 2 + 2 * ((J1 : ℝ) + 1 - (J3 : ℝ)) ^ 2 := by ring
      have hsq_z : (z1 + 2) ^ 2 ≤ (t / 2 + 2) ^ 2 := by nlinarith only [hz1_nn, hz1_ub]
      have hsq_d : (1.477 * t) ^ 2 ≤ ((J1 : ℝ) + 1 - (J3 : ℝ)) ^ 2 := by
        nlinarith only [ht_pos, hdiff_lb]
      have hsq_s : (2096 - 0.0462 * t) ^ 2 ≤ (2 * (J1 : ℝ) + (J3 : ℝ) + 5) ^ 2 := by
        have hpos_s : 0 ≤ 2096 - 0.0462 * t := by
          have ht_hi : t < 67 := by dsimp [t]; rw [div_lt_iff₀ (by linarith)]; linarith
          linarith
        nlinarith only [hpos_s, hsum_lb]
      nlinarith only [hT1p, hT3, hid, hsq_z, hsq_d, hsq_s, ht_pos, sq_nonneg (t - 36)]
    have hcomb : (365752 : ℝ) ≤ ((btPair 0 701 cfg701 (0, w) + btPair 1 701 cfg701 (0, w) +
        btPair 2 701 cfg701 (0, w) : ℕ) : ℝ) := by
      have hB3r : (T2 J3 : ℝ) ≤ (btPair 2 701 cfg701 (0, w) : ℝ) := by exact_mod_cast hB3
      rw [Nat.cast_add, Nat.cast_add]
      linarith only [hreal, hB0_quad, hB1_quad, hB3r]
    rw [hD]; exact_mod_cast hcomb

private lemma edge_w0_701 {u : ℝ} (hu : 0 < u) (hu_hi : u ≤ 3 * rad 701) :
    D 701 ≤ btPair 0 701 cfg701 (u, 0) + btPair 1 701 cfg701 (u, 0) +
      btPair 2 701 cfg701 (u, 0) := by
  have hr := rad_701_lt
  have hu_ub : u < 0.0615 := by linarith
  have hcone : u + 2 * (0 : ℝ) ≤ 3 * rad 701 := by linarith
  have hD : D 701 = 365752 := by decide
  have hx1_pos : 0 < x1 u 0 := by unfold x1; linarith
  have hx12 : x1 u 0 < x2 u 0 := by unfold x1 x2; linarith
  have hx23 : x2 u 0 = x3 u 0 := by unfold x2 x3; ring
  have hs1 : s1 u 0 = (2 + 2 * u) / 3 := by unfold s1 x1; ring
  have hs2 : s2 u 0 = (2 - u) / 3 := by unfold s2 x2; ring
  have hs3 : s3 u 0 = (2 - u) / 3 := by unfold s3 x3; ring
  set G1r : ℝ := 697 + 3 * 701 * u / (1 + u)
  set G2r : ℝ := 697 - 3 * 701 * u / (2 - u)
  have hGam2 : 2 * gamma2 701 u 0 / s2 u 0 = G2r := by
    have hpos : (0 : ℝ) < 2 - u := by linarith
    dsimp [G2r]; unfold gamma2; rw [hs2]; push_cast; field_simp; ring
  have hGam3 : 2 * gamma3 701 u 0 / s3 u 0 = G2r := by
    have hpos : (0 : ℝ) < 2 - u := by linarith
    dsimp [G2r]; unfold gamma3; rw [hs3]; push_cast; field_simp; ring
  set J1 : ℤ := ⌈G1r⌉
  set J2 : ℤ := ⌈G2r⌉
  have hG1_lo : (697 : ℝ) < G1r := by
    dsimp [G1r]; have : 0 < 3 * 701 * u / (1 + u) := div_pos (by linarith) (by linarith); linarith
  have hG1_hi : G1r < 825 := by
    dsimp [G1r]
    have : 3 * 701 * u / (1 + u) < 128 := by rw [div_lt_iff₀ (by linarith)]; linarith
    linarith
  have hG2_lo : (630 : ℝ) < G2r := by
    dsimp [G2r]
    have : 3 * 701 * u / (2 - u) < 67 := by rw [div_lt_iff₀ (by linarith)]; linarith
    linarith
  have hG2_hi : G2r < 697 := by
    dsimp [G2r]; have : 0 < 3 * 701 * u / (2 - u) := div_pos (by linarith) (by linarith); linarith
  have hJ1_ge : 698 ≤ J1 := by
    have : (697 : ℤ) < J1 := Int.lt_ceil.2 (by exact_mod_cast hG1_lo); omega
  have hJ1_le : J1 ≤ 825 := Int.ceil_le.2 (by exact_mod_cast hG1_hi.le)
  have hJ2_ge : 631 ≤ J2 := by
    have : (630 : ℤ) < J2 := Int.lt_ceil.2 (by exact_mod_cast hG2_lo); omega
  have hJ2_le : J2 ≤ 697 := Int.ceil_le.2 (by exact_mod_cast hG2_hi.le)
  -- `S1 = J1 - 1` is full for pair 0 (`k = 0`), giving `T2 J1 ≤ btPair 0`
  have hB0 : T2 J1 ≤ btPair 0 701 cfg701 (u, 0) := by
    set S1 : ℕ := (J1 - 1).toNat
    have hS1_eq : (S1 : ℤ) + 1 = J1 := by omega
    have hS1_lt : (S1 : ℝ) < G1r := by
      have h1 := Int.ceil_lt_add_one G1r
      have h2 : (S1 : ℝ) = (J1 : ℝ) - 1 := by exact_mod_cast (by omega : (S1 : ℤ) = J1 - 1)
      linarith
    have hfull0 : isFullHp 0 701 S1 (u, 0) := by
      simp only [isFullHp, evalForm, hpForm]
      dsimp [G1r] at hS1_lt
      have h1 : (S1 : ℝ) - 697 < 3 * 701 * u / (1 + u) := by linarith
      rw [lt_div_iff₀ (by linarith)] at h1
      push_cast; linarith
    have := T2_le_btPair_of_isFull (isFullHp_701_zero hu.le le_rfl hcone 0) (by omega) hfull0
    rwa [hS1_eq] at this
  -- `S2 = J2 - 1` is full for pairs 1 and 2, giving `T2 J2 ≤ btPair 1` and `T2 J2 ≤ btPair 2`
  have hB1_full : T2 J2 ≤ btPair 1 701 cfg701 (u, 0) := by
    set S2 : ℕ := (J2 - 1).toNat
    have hS2_eq : (S2 : ℤ) + 1 = J2 := by omega
    have hS2_lt : (S2 : ℝ) < 2 * gamma2 701 u 0 / (x1 u 0 + x3 u 0) := by
      have hx13_s : x1 u 0 + x3 u 0 = s2 u 0 := by unfold s2 x1 x2 x3; ring
      rw [hx13_s, hGam2]
      have h1 := Int.ceil_lt_add_one G2r
      have h2 : (S2 : ℝ) = (J2 : ℝ) - 1 := by exact_mod_cast (by omega : (S2 : ℤ) = J2 - 1)
      linarith
    have hfull := cor_P1_full_of_lt hx1_pos (by linarith) hS2_lt
    have hG := G2_le_btPair_701 hu.le le_rfl (by linarith) hcone (S := S2) (by omega)
    unfold G2 at hG; rw [Gval_of_full hfull, hS2_eq] at hG; exact hG
  have hB2_full : T2 J2 ≤ btPair 2 701 cfg701 (u, 0) := by
    set S2 : ℕ := (J2 - 1).toNat
    have hS2_eq : (S2 : ℤ) + 1 = J2 := by omega
    have hS2_lt : (S2 : ℝ) < 2 * gamma3 701 u 0 / (x1 u 0 + x2 u 0) := by
      have hx12_s : x1 u 0 + x2 u 0 = s3 u 0 := by unfold s3 x1 x2 x3; ring
      rw [hx12_s, hGam3]
      have h1 := Int.ceil_lt_add_one G2r
      have h2 : (S2 : ℝ) = (J2 : ℝ) - 1 := by exact_mod_cast (by omega : (S2 : ℤ) = J2 - 1)
      linarith
    have hfull := cor_P1_full_of_lt hx1_pos hx12.le hS2_lt
    have hG := G3_le_btPair_701 hu le_rfl hcone (S := S2) (by omega)
    unfold G3 at hG; rw [Gval_of_full hfull, hS2_eq] at hG; exact hG
  -- Quadratic lower bound at `S = J2.toNat`
  set z2 : ℝ := (s2 u 0 / u) * ((J2 : ℝ) - G2r)
  have hB1_quad : (T2 (J2 + 1) : ℝ) - (z2 + 2) ^ 2 / 4 ≤ (btPair 1 701 cfg701 (u, 0) : ℝ) := by
    have hq := cor_P1_quad_bound (q := x3 u 0) (g := gamma2 701 u 0) hx1_pos
      (by rw [← hx23]; exact hx12) J2.toNat
    have hG : (G2 701 u 0 J2.toNat : ℝ) ≤ (btPair 1 701 cfg701 (u, 0) : ℝ) := by
      exact_mod_cast G2_le_btPair_701 hu.le le_rfl (by linarith) hcone (S := J2.toNat) (by omega)
    have hJeq : (J2.toNat : ℤ) = J2 := Int.toNat_of_nonneg (by omega)
    have hJeqr : (J2.toNat : ℝ) = (J2 : ℝ) := by exact_mod_cast hJeq
    have hx13_s : x1 u 0 + x3 u 0 = s2 u 0 := by unfold s2 x1 x2 x3; ring
    have hdiff : x3 u 0 - x1 u 0 = u := by unfold x1 x3; ring
    rw [hJeq] at hq; dsimp only at hq
    rw [hx13_s, hdiff, hGam2, hJeqr] at hq
    unfold G2 at hG; linarith
  have hB2_quad : (T2 (J2 + 1) : ℝ) - (z2 + 2) ^ 2 / 4 ≤ (btPair 2 701 cfg701 (u, 0) : ℝ) := by
    have hq := cor_P1_quad_bound (g := gamma3 701 u 0) hx1_pos hx12 J2.toNat
    have hG : (G3 701 u 0 J2.toNat : ℝ) ≤ (btPair 2 701 cfg701 (u, 0) : ℝ) := by
      exact_mod_cast G3_le_btPair_701 hu le_rfl hcone (S := J2.toNat) (by omega)
    have hJeq : (J2.toNat : ℤ) = J2 := Int.toNat_of_nonneg (by omega)
    have hJeqr : (J2.toNat : ℝ) = (J2 : ℝ) := by exact_mod_cast hJeq
    have hx12_s : x1 u 0 + x2 u 0 = s3 u 0 := by unfold s3 x1 x2 x3; ring
    have hdiff : x2 u 0 - x1 u 0 = u := by unfold x1 x2; ring
    rw [hJeq] at hq; dsimp only at hq
    rw [hx12_s, hdiff, hGam3, hJeqr, show s3 u 0 = s2 u 0 by rw [hs2, hs3]] at hq
    unfold G3 at hG; linarith
  have hsumG : G1r + 2 * G2r = 2091 - 9 * 701 * u ^ 2 / ((1 + u) * (2 - u)) := by
    dsimp [G1r, G2r]
    have h1 : (1 + u : ℝ) ≠ 0 := by linarith
    have h2 : (2 - u : ℝ) ≠ 0 := by linarith
    field_simp; ring
  have hdiffG : G1r - G2r = 9 * 701 * u / ((1 + u) * (2 - u)) := by
    dsimp [G1r, G2r]
    have h1 : (1 + u : ℝ) ≠ 0 := by linarith
    have h2 : (2 - u : ℝ) ≠ 0 := by linarith
    field_simp; ring
  have hT1 := T2_ge_sq_sub (m := J1) (by omega)
  have hT2 := T2_ge_sq_sub (m := J2) (by omega)
  have hT2p : (((J2 : ℝ) + 2) ^ 2 - 1) / 4 ≤ (T2 (J2 + 1) : ℝ) := by
    have h := T2_ge_sq_sub (m := J2 + 1) (by omega)
    push_cast at h; linarith
  by_cases hsum : 2092 ≤ J1 + 2 * J2
  · by_cases hJ1_698 : J1 = 698
    · have hJ2_eq : J2 = 697 := by omega
      have hT : 365752 ≤ T2 698 + 2 * T2 697 := by decide
      rw [hJ1_698] at hB0; rw [hJ2_eq] at hB1_full hB2_full; rw [hD]; omega
    · have hreal : (365752 : ℝ) ≤ (T2 J1 : ℝ) + 2 * (T2 J2 : ℝ) := by
        have hdiff : (2 : ℝ) ≤ (J1 : ℝ) - (J2 : ℝ) := by
          have : (2 : ℤ) ≤ J1 - J2 := by omega
          exact_mod_cast this
        have hsumr : (2092 : ℝ) ≤ (J1 : ℝ) + 2 * (J2 : ℝ) := by exact_mod_cast hsum
        have hid : 3 * (((J1 : ℝ) + 1) ^ 2 + 2 * ((J2 : ℝ) + 1) ^ 2) =
            ((J1 : ℝ) + 2 * (J2 : ℝ) + 3) ^ 2 + 2 * ((J1 : ℝ) - (J2 : ℝ)) ^ 2 := by ring
        nlinarith only [hT1, hT2, hid, hsumr, hdiff]
      have hnat : 365752 ≤ T2 J1 + 2 * T2 J2 := by
        have : (365752 : ℝ) ≤ ((T2 J1 + 2 * T2 J2 : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      rw [hD]; omega
  · set t : ℝ := 3 * 701 * u / (1 + u)
    set E : ℝ := 9 * 701 * u ^ 2 / ((1 + u) * (2 - u))
    have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
    have hE_nn : 0 ≤ E := div_nonneg (by positivity) (by nlinarith only [hu, hu_ub])
    have hE_eq : E = t ^ 2 * ((1 + u) / (701 * (2 - u))) := by
      dsimp [E, t]
      have h1 : (1 + u : ℝ) ≠ 0 := by linarith
      have h2 : (2 - u : ℝ) ≠ 0 := by linarith
      field_simp; ring
    have hD_lb : 1.5 * t ≤ G1r - G2r := by
      rw [hdiffG]
      have hdeq : 9 * 701 * u / ((1 + u) * (2 - u)) = 3 / (2 - u) * t := by
        dsimp [t]
        have h1 : (1 + u : ℝ) ≠ 0 := by linarith
        have h2 : (2 - u : ℝ) ≠ 0 := by linarith
        field_simp; ring
      rw [hdeq]
      have hfrac : (1.5 : ℝ) ≤ 3 / (2 - u) := by rw [le_div_iff₀ (by linarith)]; linarith
      exact mul_le_mul_of_nonneg_right hfrac ht_pos.le
    by_cases hu2 : (0.035 : ℝ) < u
    · -- `0.035 < u < 0.0615`: `t ≥ 71`, full-level bound beats `D 701` directly
      have ht_lo : (71 : ℝ) ≤ t := by dsimp [t]; rw [le_div_iff₀ (by linarith)]; linarith
      have hE_ub : E ≤ t ^ 2 * 0.000782 := by
        rw [hE_eq]
        have hfrac : (1 + u) / (701 * (2 - u)) ≤ 0.000782 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        exact mul_le_mul_of_nonneg_left hfrac (sq_nonneg t)
      have hsum_lb : 2094 - E ≤ (J1 : ℝ) + 2 * (J2 : ℝ) + 3 := by
        have h1 : G1r ≤ (J1 : ℝ) := Int.le_ceil G1r
        have h2 : G2r ≤ (J2 : ℝ) := Int.le_ceil G2r
        dsimp [E] at *; linarith
      have hdiff_lb : 1.5 * t - 1 ≤ (J1 : ℝ) - (J2 : ℝ) := by
        have h1 : G1r ≤ (J1 : ℝ) := Int.le_ceil G1r
        have h2 : (J2 : ℝ) < G2r + 1 := Int.ceil_lt_add_one G2r
        linarith
      have hE_small : E < 12 := by
        dsimp [E]; rw [div_lt_iff₀ (by nlinarith only [hu, hu_ub])]; nlinarith only [hu, hu_ub]
      have hsq_s : 4384836 - 4188 * E ≤ ((J1 : ℝ) + 2 * (J2 : ℝ) + 3) ^ 2 := by
        nlinarith only [hsum_lb, hE_nn, hE_small]
      have hsq_d : (1.5 * t - 1) ^ 2 ≤ ((J1 : ℝ) - (J2 : ℝ)) ^ 2 := by
        nlinarith only [hdiff_lb, ht_lo]
      have hreal : (365752 : ℝ) ≤ (T2 J1 : ℝ) + 2 * (T2 J2 : ℝ) := by
        have hid : 3 * (((J1 : ℝ) + 1) ^ 2 + 2 * ((J2 : ℝ) + 1) ^ 2) =
            ((J1 : ℝ) + 2 * (J2 : ℝ) + 3) ^ 2 + 2 * ((J1 : ℝ) - (J2 : ℝ)) ^ 2 := by ring
        have h1 : 4384836 - 4188 * (t ^ 2 * 0.000782) ≤ ((J1 : ℝ) + 2 * (J2 : ℝ) + 3) ^ 2 := by
          linarith only [hsq_s, hE_ub]
        have h2 : (4389024 : ℝ) ≤ 4384836 - 4188 * (t ^ 2 * 0.000782) +
            2 * (1.5 * t - 1) ^ 2 - 9 := by
          nlinarith only [ht_lo]
        linarith only [hT1, hT2, hid, h1, hsq_d, h2]
      have hnat : 365752 ≤ T2 J1 + 2 * T2 J2 := by
        have : (365752 : ℝ) ≤ ((T2 J1 + 2 * T2 J2 : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      rw [hD]; omega
    · -- `0 < u ≤ 0.035`: `t ≤ 72`, quadratic bound at `S = J2` beats `D 701`
      have ht_hi : t ≤ 72 := by dsimp [t]; rw [div_le_iff₀ (by linarith)]; linarith
      have hE_ub : E ≤ t ^ 2 * 0.000752 := by
        rw [hE_eq]
        have hfrac : (1 + u) / (701 * (2 - u)) ≤ 0.000752 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        exact mul_le_mul_of_nonneg_left hfrac (sq_nonneg t)
      have hE_small : E < 4 := by
        have : t ^ 2 ≤ 72 ^ 2 := by nlinarith only [ht_pos, ht_hi]
        linarith
      have hz2_nn : 0 ≤ z2 := mul_nonneg (div_nonneg (by rw [hs2]; linarith) hu.le)
        (sub_nonneg.2 (Int.le_ceil G2r))
      have hz2_ub : z2 ≤ t / 2 := by
        have hJ1_ge_G1 : 0 ≤ (J1 : ℝ) - G1r := sub_nonneg.2 (Int.le_ceil G1r)
        have hJ_sum_le : ((J1 : ℝ) + 2 * (J2 : ℝ)) ≤ 2091 := by
          have : J1 + 2 * J2 ≤ 2091 := by omega
          exact_mod_cast this
        have h2diff : 2 * ((J2 : ℝ) - G2r) ≤ E := by linarith only [hsumG, hJ1_ge_G1, hJ_sum_le]
        have hstep : (2 - u) / 3 / u * ((J2 : ℝ) - G2r) ≤ (2 - u) / 3 / u * (E / 2) :=
          mul_le_mul_of_nonneg_left (by linarith only [h2diff])
            (div_nonneg (div_nonneg (by linarith only [hu_ub]) (by norm_num)) hu.le)
        have hsimp : (2 - u) / 3 / u * (E / 2) = t / 2 := by
          dsimp [E, t]
          have hune : u ≠ 0 := ne_of_gt hu
          have h1u : (1 + u : ℝ) ≠ 0 := by linarith only [hu]
          have h2u : (2 - u : ℝ) ≠ 0 := by linarith only [hu_ub]
          field_simp; ring
        have hz2_eq : z2 = (2 - u) / 3 / u * ((J2 : ℝ) - G2r) := by dsimp [z2]; rw [hs2]
        linarith only [hz2_eq, hstep, hsimp]
      have hsum_lb : 2096 - E ≤ (J1 : ℝ) + 2 * (J2 : ℝ) + 5 := by
        have h1 : G1r ≤ (J1 : ℝ) := Int.le_ceil G1r
        have h2 : G2r ≤ (J2 : ℝ) := Int.le_ceil G2r
        linarith only [hsumG, h1, h2]
      have hsq_s : 4393216 - 4192 * E ≤ ((J1 : ℝ) + 2 * (J2 : ℝ) + 5) ^ 2 := by
        nlinarith only [hsum_lb, hE_nn, hE_small]
      have hsq_z : (z2 + 2) ^ 2 ≤ (t / 2 + 2) ^ 2 := by nlinarith only [hz2_nn, hz2_ub]
      have hid : 3 * (((J1 : ℝ) + 1) ^ 2 + 2 * ((J2 : ℝ) + 2) ^ 2) =
          ((J1 : ℝ) + 2 * (J2 : ℝ) + 5) ^ 2 + 2 * ((J1 : ℝ) - (J2 : ℝ) - 1) ^ 2 := by ring
      have h1 : 4393216 - 4192 * (t ^ 2 * 0.000752) ≤ ((J1 : ℝ) + 2 * (J2 : ℝ) + 5) ^ 2 := by
        linarith only [hsq_s, hE_ub]
      have hreal : (365752 : ℝ) ≤
          (T2 J1 : ℝ) + 2 * ((T2 (J2 + 1) : ℝ) - (z2 + 2) ^ 2 / 4) := by
        by_cases ht2 : t ≤ 2
        · have h2 : (4389024 : ℝ) ≤ 4393216 - 4192 * (t ^ 2 * 0.000752) - 9 -
              6 * (t / 2 + 2) ^ 2 := by
            have ht_sq : t ^ 2 ≤ 4 := by nlinarith only [ht_pos, ht2]
            nlinarith only [ht_pos, ht2, ht_sq]
          have hnn : 0 ≤ ((J1 : ℝ) - (J2 : ℝ) - 1) ^ 2 := sq_nonneg _
          linarith only [hT1, hT2p, hid, h1, hsq_z, h2, hnn]
        · have hdiff_lb : 1.5 * t - 2 ≤ (J1 : ℝ) - (J2 : ℝ) - 1 := by
            have h1' : G1r ≤ (J1 : ℝ) := Int.le_ceil G1r
            have h2' : (J2 : ℝ) < G2r + 1 := Int.ceil_lt_add_one G2r
            linarith
          have hsq_d : (1.5 * t - 2) ^ 2 ≤ ((J1 : ℝ) - (J2 : ℝ) - 1) ^ 2 := by
            nlinarith only [hdiff_lb, ht2]
          have h2 : (4389024 : ℝ) ≤ 4393216 - 4192 * (t ^ 2 * 0.000752) +
              2 * (1.5 * t - 2) ^ 2 - 9 - 6 * (t / 2 + 2) ^ 2 := by
            have ht_sq : t ^ 2 ≤ 72 * t := by nlinarith only [ht_pos, ht_hi]
            nlinarith only [ht2, ht_hi, ht_sq]
          linarith only [hT1, hT2p, hid, h1, hsq_d, hsq_z, h2]
      have hcomb : (365752 : ℝ) ≤ ((btPair 0 701 cfg701 (u, 0) + btPair 1 701 cfg701 (u, 0) +
          btPair 2 701 cfg701 (u, 0) : ℕ) : ℝ) := by
        have hB0r : (T2 J1 : ℝ) ≤ (btPair 0 701 cfg701 (u, 0) : ℝ) := by exact_mod_cast hB0
        rw [Nat.cast_add, Nat.cast_add]
        linarith only [hreal, hB0r, hB1_quad, hB2_quad]
      rw [hD]; exact_mod_cast hcomb

theorem arrVerifyPass_ground : ArrVerifyPass 701 cfg701 := by
  refine ⟨le_rfl, fun _ => by simp [cfg701], ?_⟩
  intro v hv hv0
  rcases v with ⟨u, w⟩
  rcases hv.1 with ⟨hu, hw, hcone⟩
  dsimp only [cfg701] at hu hw hcone
  have h0 : isFullHp 0 701 (cfg701.slo 0) (u, w) ∧ isFullHp 1 701 (cfg701.slo 1) (u, w) ∧
      isFullHp 2 701 (cfg701.slo 2) (u, w) :=
    ⟨isFullHp_701_zero hu hw hcone 0, isFullHp_701_zero hu hw hcone 1, isFullHp_701_zero hu hw hcone 2⟩
  have hodd : ¬ Even 701 := by decide
  unfold arrVal
  simp only [h0, hodd, and_self, ↓reduceIte]
  rcases eq_or_lt_of_le hu with rfl | hu'
  · have hw' : 0 < w := by
      rcases eq_or_lt_of_le hw with rfl | h
      · exact False.elim (hv0 rfl)
      · exact h
    exact edge_u0_701 hw' (by linarith)
  · rcases eq_or_lt_of_le hw with rfl | hw'
    · exact edge_w0_701 hu' (by linarith)
    · have hA := theorem_A_ge_700 701 (by omega) u w hu' hw' hcone
      have hB : D 701 ≤ B1 701 u w + B2 701 u w + B3 701 u w := by
        rcases hA with h | ⟨hev, _⟩
        · exact h
        · exact False.elim (hodd hev)
      have ⟨h1, h2, h3⟩ := B_le_btPair_701_interior hu' hw' hcone
      omega

theorem arrVerifyPass_mutant : ¬ ArrVerifyPass 16 ⟨0, fun _ => 0, fun _ => 0, 0, 0⟩ := by
  rintro ⟨hR, _, _⟩
  have hr : 0 < rad 16 := rad_pos 16
  linarith

/-! ## Hypothesis-Satisfiability / Binder-Inhabitation Witnesses for Every Quantified Theorem in `Challenge.lean` -/

theorem theoremM_all_n_unconditional_nonvacuous :
    ∃ (n : ℕ) (_ : 3 ≤ n), True := ⟨3, le_rfl, trivial⟩

theorem barany_frankl_plus_two_refuted_all_n_unconditional_nonvacuous :
    ∃ (n : ℕ) (_ : 3 ≤ n), True := ⟨3, le_rfl, trivial⟩

theorem cutCount_le_F_all_n_isNormal_nonvacuous :
    ∃ (n : ℕ) (_ : 3 ≤ n) (a b c _t : ℝ) (_ : IsNormal a b c), True :=
  ⟨3, le_rfl, 1, 0, 0, 0, by simp [IsNormal], trivial⟩

theorem cutCount_le_F_all_n_unconditional_nonvacuous :
    ∃ (n : ℕ) (_ : 3 ≤ n) (a b c _t : ℝ) (_ : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0), True :=
  ⟨3, le_rfl, 1, 0, 0, 0, Or.inl one_ne_zero, trivial⟩

theorem theoremM_all_n_full_unconditional_nonvacuous :
    ∃ (n : ℕ) (_ : 3 ≤ n), True := ⟨3, le_rfl, trivial⟩

theorem theorem_A_upper_bound_ge_33_nonvacuous :
    ∃ (n : ℕ) (_ : 33 ≤ n) (a b c _t : ℝ) (_ : IsNormal a b c), True :=
  ⟨33, le_rfl, 1, 0, 0, 0, by simp [IsNormal], trivial⟩

theorem theorem_A_ge_33_nonvacuous :
    ∃ (n : ℕ) (_ : 33 ≤ n) (u w : ℝ) (_ : 0 < u) (_ : 0 < w)
      (_ : u + 2 * w ≤ 3 * rad n), True :=
  ⟨33, le_rfl, rad 33 / 2, rad 33 / 2, by linarith [rad_pos 33], by linarith [rad_pos 33],
    by linarith [rad_pos 33], trivial⟩

theorem maxCutCount_eq_F_ge_700_nonvacuous :
    ∃ (n : ℕ) (_ : 700 ≤ n), True := ⟨700, le_rfl, trivial⟩

theorem barany_frankl_plus_two_refuted_ge_700_nonvacuous :
    ∃ (n : ℕ) (_ : 700 ≤ n), True := ⟨700, le_rfl, trivial⟩

theorem theoremM_ge_700_nonvacuous :
    ∃ (n : ℕ) (_ : 700 ≤ n), True := ⟨700, le_rfl, trivial⟩

theorem theorem_A_upper_bound_ge_700_nonvacuous :
    ∃ (n : ℕ) (_ : 700 ≤ n) (a b c _t : ℝ) (_ : IsNormal a b c), True :=
  ⟨700, le_rfl, 1, 0, 0, 0, by simp [IsNormal], trivial⟩

theorem theorem_A_ge_700_nonvacuous :
    ∃ (n : ℕ) (_ : 700 ≤ n) (u w : ℝ) (_ : 0 < u) (_ : 0 < w)
      (_ : u + 2 * w ≤ 3 * rad n), True :=
  ⟨700, le_rfl, rad 700 / 2, rad 700 / 2, by linarith [rad_pos 700], by linarith [rad_pos 700],
    by linarith [rad_pos 700], trivial⟩

theorem maxCutCount_eq_F_3_to_32_nonvacuous :
    ∃ (n : ℕ) (_ : 3 ≤ n) (_ : n ≤ 32), True := ⟨3, le_rfl, by omega, trivial⟩

theorem cutCount_le_F_3_to_32_nonvacuous :
    ∃ (n : ℕ) (_ : 3 ≤ n) (_ : n ≤ 32) (a b c _t : ℝ) (_ : IsNormal a b c), True :=
  ⟨3, le_rfl, by omega, 1, 0, 0, 0, by simp [IsNormal], trivial⟩

theorem barany_frankl_lower_bound_nonvacuous :
    ∃ (n : ℕ) (_ : 3 ≤ n), True := ⟨3, le_rfl, trivial⟩

theorem F_le_maxCutCount_nonvacuous :
    ∃ (n : ℕ) (_ : 3 ≤ n), True := ⟨3, le_rfl, trivial⟩

theorem theoremU_bound_all_ge_2_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n) (a b c _t : ℝ) (_ : IsNormal a b c), True :=
  ⟨2, le_rfl, 1, 0, 0, 0, by simp [IsNormal], trivial⟩

theorem D_eq_Tstar_nonvacuous :
    ∃ (n : ℕ) (_ : 3 ≤ n), True := ⟨3, le_rfl, trivial⟩

theorem F_le_diag_nonvacuous :
    ∃ (n : ℕ) (_ : 3 ≤ n), True := ⟨3, le_rfl, trivial⟩

theorem F_even_nonvacuous :
    ∃ (k : ℕ) (_ : 2 ≤ k), True := ⟨2, le_rfl, trivial⟩

theorem F_odd_nonvacuous :
    ∃ (k : ℕ) (_ : 1 ≤ k), True := ⟨1, le_rfl, trivial⟩

theorem D_even_nonvacuous :
    ∃ (k : ℕ) (_ : 2 ≤ k), True := ⟨2, le_rfl, trivial⟩

theorem D_odd_nonvacuous :
    ∃ (k : ℕ) (_ : 1 ≤ k), True := ⟨1, le_rfl, trivial⟩

theorem lemma_P_pairing_bound_nonvacuous :
    ∃ (p q : ℝ) (_ : 0 < p) (_ : p ≤ q) (_α _β : ℝ) (_S : ℕ), True :=
  ⟨1, 1, zero_lt_one, le_rfl, 0, 0, 0, trivial⟩

theorem lemma_C_coupling_nonvacuous :
    ∃ (c : ℕ) (_ : 1 ≤ c) (u w _t : ℝ) (_ : 0 ≤ u) (_ : 0 ≤ w)
      (_ : (u, w) ≠ (0, 0)) (_ : inK c u w), True :=
  ⟨1, le_rfl, 0, 1 / 100, 0, le_rfl, by norm_num, by norm_num,
    by unfold inK; norm_num, trivial⟩

theorem lemma_H_vertex_principle_nonvacuous :
    ∃ (R1 : ℝ) (A : Finset AffForm) (_ : ∀ ℓ ∈ A, NonDegen ℓ)
      (_ : sideU ∈ A) (_ : sideW ∈ A) (_ : sideTop R1 ∈ A)
      (f : ℝ × ℝ → ℕ)
      (_ : ∀ q₁ q₂ : ℝ × ℝ, inZone R1 q₁ → inZone R1 q₂ →
        (∀ ℓ ∈ A, 0 < evalForm ℓ q₁ → 0 < evalForm ℓ q₂) → f q₁ ≤ f q₂)
      (p : ℝ × ℝ) (_ : inZone R1 p) (_ : p ≠ (0, 0)), True := by
  refine ⟨1, {sideU, sideW, sideTop 1}, ?_, by simp, by simp, by simp, fun _ => 0,
    fun _ _ _ _ _ => le_rfl, (1 / 2, 0), ?_, by norm_num, trivial⟩
  · intro ℓ hℓ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
    rcases hℓ with rfl | rfl | rfl <;> simp [NonDegen, sideU, sideW, sideTop]
  · unfold inZone; norm_num

theorem prop_V_arr_verify_sound_nonvacuous :
    ∃ (n : ℕ) (_ : 16 ≤ n) (cfg : ArrVerifyCfg) (_ : ArrVerifyPass n cfg)
      (a b c _t : ℝ) (_ : IsNormal a b c), True :=
  ⟨701, by omega, cfg701, arrVerifyPass_ground, 1, 0, 0, 0, by simp [IsNormal], trivial⟩

theorem stdArithPlane_card_le_F_all_n_unconditional_nonvacuous :
    ∃ (n : ℕ) (_ : 3 ≤ n) (a b c : ℕ) (_ : 0 < a + b + c) (_μ : ℤ), True :=
  ⟨3, le_rfl, 1, 0, 0, by omega, 0, trivial⟩

theorem cutSet_eq_stdArithPlaneZ_half_nonvacuous :
    ∃ (_n a b c : ℕ) (_ : 0 < a + b + c) (_m : ℤ), True :=
  ⟨3, 1, 0, 0, by omega, 0, trivial⟩

theorem stdArithPlaneZ_iff_andresVoxel_nonvacuous :
    ∃ (_a _b _c : ℕ) (_m : ℤ) (_z : Cell), True :=
  ⟨1, 1, 1, 0, (0, 0, 0), trivial⟩

theorem maxCutCount2D_eq_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n), True := ⟨1, le_rfl, trivial⟩

theorem cutCount2D_witness_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n), True := ⟨1, le_rfl, trivial⟩

/-! ## Affirmative and Negative Definition Calibration Tests -/

theorem plane_ground : (0, 0, 0) ∈ plane 1 1 1 0 := by simp [plane]
theorem plane_mutant : (1, 0, 0) ∉ plane 1 1 1 0 := by simp [plane]

theorem openCube_ground : ((1 / 2 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ OpenCube (0, 0, 0) := by
  simp [OpenCube]; norm_num
theorem openCube_mutant : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∉ OpenCube (0, 0, 0) := by
  simp [OpenCube]

theorem meets_ground : Meets 1 1 1 (3 / 2) (0, 0, 0) :=
  ⟨(1 / 2, 1 / 2, 1 / 2), ⟨by simp [plane]; norm_num, openCube_ground⟩⟩
theorem meets_mutant : ¬ Meets 1 1 1 0 (0, 0, 0) := by
  rintro ⟨⟨x, y, z⟩, hpl, hcu⟩
  simp only [plane, Set.mem_ofPred_eq] at hpl
  simp only [OpenCube, Set.mem_ofPred_eq] at hcu
  linarith

theorem isNormal_ground : IsNormal 1 0 0 := by simp [IsNormal]
theorem isNormal_mutant : ¬ IsNormal 0 0 0 := by simp [IsNormal]

theorem cells_ground : (0, 0, 0) ∈ cells 1 := by decide
theorem cells_mutant : (1, 0, 0) ∉ cells 1 := by decide

theorem cutSet_ground : (0, 0, 0) ∈ cutSet 1 1 1 1 (3 / 2) := by
  classical
  simp only [cutSet, Finset.mem_filter]
  exact ⟨cells_ground, meets_ground⟩
theorem cutSet_mutant : (0, 0, 0) ∉ cutSet 1 1 1 1 0 := by
  classical
  simp only [cutSet, Finset.mem_filter, not_and]
  intro _; exact meets_mutant

theorem cutCount_ground : cutCount 2 1 1 1 3 = 6 := cutCount_two_unperturbed_central
theorem cutCount_mutant : cutCount 2 1 1 1 3 ≠ 7 := by rw [cutCount_ground]; decide

theorem maxCutCount_ground : maxCutCount 1 = 1 := maxCutCount_one
theorem maxCutCount_mutant : maxCutCount 1 ≠ 0 := by rw [maxCutCount_ground]; decide

theorem F_ground : F 3 = 19 := by decide
theorem F_mutant : F 3 ≠ 20 := by decide

theorem D_ground : D 3 = 0 := by decide
theorem D_mutant : D 3 ≠ 1 := by decide

theorem T2_ground : T2 3 = 4 := by decide
theorem T2_mutant : T2 3 ≠ 0 := by decide

theorem Tstar_ground : Tstar 4 = 1 := by decide
theorem Tstar_mutant : Tstar 4 ≠ 0 := by decide

theorem Ubound_ground : Ubound 2 = 7 := by decide
theorem Ubound_mutant : Ubound 2 ≠ 6 := by decide

theorem mDiagFormula_ground : mDiagFormula 3 = 19 := by decide
theorem mDiagFormula_mutant : mDiagFormula 3 ≠ 20 := by decide

theorem triNat_ground : (0, 0) ∈ triNat 1 1 1 := by
  classical
  simp [triNat]
theorem triNat_mutant : (1, 0) ∉ triNat 1 1 1 := by
  classical
  simp [triNat]

theorem delta_ground : Delta 1 1 1 = 1 := by
  classical
  have h : triNat 1 1 1 = {(0, 0)} := by
    ext ⟨a, b⟩
    simp only [triNat, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb⟩, hlt⟩
      have ha1 : a < 1 := by
        have h1 : ⌈(1 : ℝ) / 1⌉₊ = 1 := by norm_num
        omega
      have hb1 : b < 1 := by
        have h1 : ⌈(1 : ℝ) / 1⌉₊ = 1 := by norm_num
        omega
      omega
    · rintro ⟨rfl, rfl⟩
      norm_num
  unfold Delta; rw [h]; rfl
theorem delta_mutant : Delta 1 1 1 ≠ 0 := by rw [delta_ground]; decide

theorem rad_ground : 0 < rad 3 := rad_pos 3
theorem rad_mutant : rad 3 ≠ 0 := ne_of_gt (rad_pos 3)

theorem x1_ground : x1 0 0 = 1 / 3 := by simp [x1]
theorem x1_mutant : x1 0 0 ≠ 0 := by simp [x1]
theorem x2_ground : x2 0 0 = 1 / 3 := by simp [x2]
theorem x2_mutant : x2 0 0 ≠ 0 := by simp [x2]
theorem x3_ground : x3 0 0 = 1 / 3 := by simp [x3]
theorem x3_mutant : x3 0 0 ≠ 0 := by simp [x3]

theorem s1_ground : s1 0 0 = 2 / 3 := by simp [s1, x1]; norm_num
theorem s1_mutant : s1 0 0 ≠ 0 := by rw [s1_ground]; norm_num
theorem s2_ground : s2 0 0 = 2 / 3 := by simp [s2, x2]; norm_num
theorem s2_mutant : s2 0 0 ≠ 0 := by rw [s2_ground]; norm_num
theorem s3_ground : s3 0 0 = 2 / 3 := by simp [s3, x3]; norm_num
theorem s3_mutant : s3 0 0 ≠ 0 := by rw [s3_ground]; norm_num

theorem alpha1_ground : alpha1 4 0 0 0 = 2 := by simp [alpha1, s1, x1]; norm_num
theorem alpha1_mutant : alpha1 4 0 0 0 ≠ 0 := by rw [alpha1_ground]; norm_num
theorem alpha2_ground : alpha2 4 0 0 0 = 2 := by simp [alpha2, s2, x2]; norm_num
theorem alpha2_mutant : alpha2 4 0 0 0 ≠ 0 := by rw [alpha2_ground]; norm_num
theorem alpha3_ground : alpha3 4 0 0 0 = 2 := by simp [alpha3, s3, x3]; norm_num
theorem alpha3_mutant : alpha3 4 0 0 0 ≠ 0 := by rw [alpha3_ground]; norm_num

theorem beta1_ground : beta1 4 0 0 3 = 1 := by simp [beta1, x1]; norm_num
theorem beta1_mutant : beta1 4 0 0 3 ≠ 0 := by rw [beta1_ground]; norm_num
theorem beta2_ground : beta2 4 0 0 3 = 1 := by simp [beta2, x2]; norm_num
theorem beta2_mutant : beta2 4 0 0 3 ≠ 0 := by rw [beta2_ground]; norm_num
theorem beta3_ground : beta3 4 0 0 3 = 1 := by simp [beta3, x3]; norm_num
theorem beta3_mutant : beta3 4 0 0 3 ≠ 0 := by rw [beta3_ground]; norm_num

theorem missedCount_ground : 1 ≤ missedCount 7 0 0 3 := by
  have h1 : 1 ≤ Delta (x2 0 0) (x3 0 0) (alpha1 7 0 0 3) := by
    classical
    unfold Delta
    apply Finset.card_pos.2
    refine ⟨(0, 0), ?_⟩
    simp [triNat, x2, x3, alpha1, s1, x1]
    norm_num
  unfold missedCount
  omega

theorem missedCount_mutant : missedCount 7 0 0 3 ≠ 0 := by
  have := missedCount_ground; omega

theorem cap_ground : cap 4 = 3 := by decide
theorem cap_mutant : cap 4 ≠ 2 := by decide

theorem lval_ground : Lval 1 1 1 0 = 1 := by simp [Lval, cap]
theorem lval_mutant : Lval 1 1 0 0 ≠ 1 := by simp [Lval]

theorem gval_ground : Gval 1 1 1 0 = 1 := by simp [Gval, Lval, cap, T2]
theorem gval_mutant : Gval 1 1 0 0 ≠ 1 := by simp [Gval, Lval, T2]

theorem gamma1_ground : gamma1 7 0 0 = 1 := by simp [gamma1, s1, x1]; norm_num
theorem gamma1_mutant : gamma1 7 0 0 ≠ 0 := by rw [gamma1_ground]; norm_num
theorem gamma2_ground : gamma2 7 0 0 = 1 := by simp [gamma2, s2, x2]; norm_num
theorem gamma2_mutant : gamma2 7 0 0 ≠ 0 := by rw [gamma2_ground]; norm_num
theorem gamma3_ground : gamma3 7 0 0 = 1 := by simp [gamma3, s3, x3]; norm_num
theorem gamma3_mutant : gamma3 7 0 0 ≠ 0 := by rw [gamma3_ground]; norm_num

theorem g1_ground : G1 7 0 0 0 = 1 := by
  simp [G1, Gval, Lval, x2, x3, gamma1, s1, x1, cap, T2]; norm_num
theorem g1_mutant : G1 7 0 0 0 ≠ 0 := by rw [g1_ground]; decide
theorem g2_ground : G2 7 0 0 0 = 1 := by
  simp [G2, Gval, Lval, x1, x3, gamma2, s2, x2, cap, T2]; norm_num
theorem g2_mutant : G2 7 0 0 0 ≠ 0 := by rw [g2_ground]; decide
theorem g3_ground : G3 7 0 0 0 = 1 := by
  simp [G3, Gval, Lval, x1, x2, gamma3, s3, x3, cap, T2]; norm_num
theorem g3_mutant : G3 7 0 0 0 ≠ 0 := by rw [g3_ground]; decide

theorem b1_ground : 1 ≤ B1 7 0 0 := by
  have h := G1_le_B1 (n := 7) (by omega) (by unfold x1; norm_num) le_rfl le_rfl 0
  rwa [g1_ground] at h
theorem b1_mutant : B1 7 0 0 ≠ 0 := by have := b1_ground; omega

theorem b2_ground : 1 ≤ B2 7 0 0 := by
  have h := G2_le_B2 (n := 7) (by omega) (by unfold x1; norm_num) le_rfl le_rfl 0
  rwa [g2_ground] at h
theorem b2_mutant : B2 7 0 0 ≠ 0 := by have := b2_ground; omega

theorem b3_ground : 1 ≤ B3 7 0 0 := by
  have h := G3_le_B3 (n := 7) (by omega) (by unfold x1; norm_num) le_rfl le_rfl 0
  rwa [g3_ground] at h
theorem b3_mutant : B3 7 0 0 ≠ 0 := by have := b3_ground; omega

theorem inK_ground : inK 1 0 (1 / 100) := by unfold inK; norm_num
theorem inK_mutant : ¬ inK 1 1 1 := by unfold inK; norm_num

theorem evalForm_ground : evalForm (1, 2, 3) (1, 1) = 6 := by simp [evalForm]; norm_num
theorem evalForm_mutant : evalForm (1, 2, 3) (1, 1) ≠ 0 := by rw [evalForm_ground]; norm_num

theorem detForm_ground : detForm (1, 0, 0) (0, 1, 0) = 1 := by simp [detForm]
theorem detForm_mutant : detForm (1, 0, 0) (0, 1, 0) ≠ 0 := by rw [detForm_ground]; norm_num

theorem nonDegen_ground : NonDegen sideU := by simp [NonDegen, sideU]
theorem nonDegen_mutant : ¬ NonDegen (0, 0, 1) := by simp [NonDegen]

theorem inZone_ground : inZone 1 (0, 0) := by simp [inZone]
theorem inZone_mutant : ¬ inZone 1 (-1, 0) := by simp [inZone]

theorem sideU_ground : sideU = (-1, 0, 0) := rfl
theorem sideU_mutant : sideU ≠ (0, 0, 0) := by simp [sideU]

theorem sideW_ground : sideW = (0, -1, 0) := rfl
theorem sideW_mutant : sideW ≠ (0, 0, 0) := by simp [sideW]

theorem sideTop_ground : sideTop 1 = (1, 2, -1) := rfl
theorem sideTop_mutant : sideTop 1 ≠ (0, 0, 0) := by simp [sideTop]

theorem isVertex_ground : IsVertex 1 {sideU, sideW, sideTop 1} (0, 0) := by
  refine ⟨inZone_ground, sideU, by simp, sideW, by simp, ?_, ?_, ?_⟩
  · simp [detForm, sideU, sideW]
  · simp [evalForm, sideU]
  · simp [evalForm, sideW]
theorem isVertex_mutant : ¬ IsVertex 1 {sideU, sideW, sideTop 1} (-1, 0) := by
  rintro ⟨hz, _⟩; exact inZone_mutant hz

theorem hpForm_ground : hpForm 0 4 0 1 = (12, 6, 0) := by simp [hpForm]; norm_num
theorem hpForm_mutant : hpForm 0 4 0 1 ≠ (0, 0, 0) := by rw [hpForm_ground]; norm_num

theorem kForm1_ground : KForm1 1 = (-11, 8, 1) := by simp [KForm1]; norm_num
theorem kForm1_mutant : KForm1 1 ≠ (0, 0, 0) := by rw [kForm1_ground]; norm_num

theorem kForm2_ground : KForm2 1 = (-8, -19, 1) := by simp [KForm2]; norm_num
theorem kForm2_mutant : KForm2 1 ≠ (0, 0, 0) := by rw [kForm2_ground]; norm_num

theorem arrLines_ground : sideU ∈ arrLines 7 cfgSmall := by
  classical
  have hodd : ¬ Even 7 := by decide
  simp [arrLines, hodd]
theorem arrLines_mutant : (0, 0, 0) ∉ arrLines 7 cfgSmall := by
  intro h
  have hnd := arrLines_nonDegen 7 cfgSmall (0, 0, 0) h
  simp [NonDegen] at hnd

theorem isFullHp_ground : isFullHp 0 7 0 (0, 0) := by
  simp [isFullHp, evalForm, hpForm, cap]; norm_num
theorem isFullHp_mutant : ¬ isFullHp 0 4 0 (0, 0) := by
  simp [isFullHp, evalForm, hpForm, cap]

theorem ltrunc_ground : Ltrunc 0 7 1 0 (0, 0) = 1 := by
  classical
  simp [Ltrunc, cap, evalForm, hpForm]; norm_num
theorem ltrunc_mutant : Ltrunc 0 4 1 0 (0, 0) ≠ 1 := by
  classical
  simp [Ltrunc, cap, evalForm, hpForm]

theorem gtrunc_ground : Gtrunc 0 7 1 0 (0, 0) = 1 := by
  unfold Gtrunc; rw [ltrunc_ground]; decide
theorem gtrunc_mutant : Gtrunc 0 4 1 0 (0, 0) ≠ 1 := by
  classical
  simp [Gtrunc, Ltrunc, cap, evalForm, hpForm, T2]

theorem lastFull_ground : lastFull 0 7 1 1 (0, 0) = 1 := by
  classical
  have h1 : isFullHp 0 7 1 (0, 0) := by simp [isFullHp, evalForm, hpForm, cap]; norm_num
  simp [lastFull, Finset.filter_singleton, h1]
theorem lastFull_mutant : lastFull 0 7 1 1 (0, 0) ≠ 0 := by rw [lastFull_ground]; decide

theorem btPair_ground : btPair 0 7 cfgSmall (0, 0) = 1 := by
  classical
  have h0 : isFullHp 0 7 0 (0, 0) := isFullHp_ground
  simp [btPair, cfgSmall, h0, lastFull, Finset.filter_singleton, T2]
theorem btPair_mutant : btPair 0 4 cfgSmall (0, 0) ≠ 1 := by
  classical
  have h0 : ¬ isFullHp 0 4 0 (0, 0) := isFullHp_mutant
  simp [btPair, cfgSmall, h0]

theorem arrVal_ground : arrVal 7 cfgSmall (0, 0) = 3 := by
  classical
  have h0 : isFullHp 0 7 0 (0, 0) := by simp [isFullHp, evalForm, hpForm, cap]; norm_num
  have h1 : isFullHp 1 7 0 (0, 0) := by simp [isFullHp, evalForm, hpForm, cap]; norm_num
  have h2 : isFullHp 2 7 0 (0, 0) := by simp [isFullHp, evalForm, hpForm, cap]; norm_num
  have hodd : ¬ Even 7 := by decide
  simp [arrVal, btPair, cfgSmall, h0, h1, h2, hodd, lastFull, Finset.filter_singleton, T2]
theorem arrVal_mutant : arrVal 4 cfgSmall (0, 0) ≠ 3 := by
  classical
  have h0 : ¬ isFullHp 0 4 0 (0, 0) := isFullHp_mutant
  simp [arrVal, cfgSmall, h0]

theorem line2D_ground : (0, 0) ∈ line2D 1 1 0 := by simp [line2D]
theorem line2D_mutant : (1, 0) ∉ line2D 1 1 0 := by simp [line2D]

theorem openSquare_ground : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ OpenSquare (0, 0) := by
  simp [OpenSquare]; norm_num
theorem openSquare_mutant : ((0 : ℝ), (0 : ℝ)) ∉ OpenSquare (0, 0) := by
  simp [OpenSquare]

theorem meets2D_ground : Meets2D 1 1 1 (0, 0) :=
  ⟨(1 / 2, 1 / 2), ⟨by simp [line2D]; norm_num, openSquare_ground⟩⟩
theorem meets2D_mutant : ¬ Meets2D 1 1 0 (0, 0) := by
  rintro ⟨⟨x, y⟩, hln, hsq⟩
  simp only [line2D, Set.mem_ofPred_eq] at hln
  simp only [OpenSquare, Set.mem_ofPred_eq] at hsq
  linarith

theorem isNormal2D_ground : IsNormal2D 1 0 := by simp [IsNormal2D]
theorem isNormal2D_mutant : ¬ IsNormal2D 0 0 := by simp [IsNormal2D]

theorem cells2D_ground : (0, 0) ∈ cells2D 1 := by decide
theorem cells2D_mutant : (1, 0) ∉ cells2D 1 := by decide

theorem cutSet2D_ground : (0, 0) ∈ cutSet2D 1 1 1 1 := by
  classical
  simp only [cutSet2D, Finset.mem_filter]
  exact ⟨cells2D_ground, meets2D_ground⟩
theorem cutSet2D_mutant : (0, 0) ∉ cutSet2D 1 1 1 0 := by
  classical
  simp only [cutSet2D, Finset.mem_filter, not_and]
  intro _; exact meets2D_mutant

theorem cutCount2D_ground : cutCount2D 1 1 1 1 = 1 := by
  classical
  have h : cutSet2D 1 1 1 1 = {(0, 0)} := by
    ext ⟨i, j⟩
    simp only [cutSet2D, cells2D, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hi, hj⟩, _⟩; omega
    · rintro ⟨rfl, rfl⟩; exact ⟨⟨by omega, by omega⟩, meets2D_ground⟩
  unfold cutCount2D; rw [h]; rfl
theorem cutCount2D_mutant : cutCount2D 1 1 1 1 ≠ 0 := by rw [cutCount2D_ground]; decide

theorem maxCutCount2D_ground : maxCutCount2D 1 = 1 := maxCutCount2D_eq 1 le_rfl
theorem maxCutCount2D_mutant : maxCutCount2D 1 ≠ 0 := by rw [maxCutCount2D_ground]; decide

theorem stdArithPlaneZ_ground : stdArithPlaneZ 1 1 1 0 (0, 0, 0) := by
  simp [stdArithPlaneZ]
theorem stdArithPlaneZ_mutant : ¬ stdArithPlaneZ 1 1 1 1 (0, 0, 0) := by
  simp [stdArithPlaneZ]

theorem andresVoxelPlane_ground : andresVoxelPlane 1 1 1 3 (0, 0, 0) := by
  simp [andresVoxelPlane]; norm_num
theorem andresVoxelPlane_mutant : ¬ andresVoxelPlane 1 1 1 10 (0, 0, 0) := by
  simp [andresVoxelPlane]; norm_num

-- 4D grid and hyperplane Trusted Definition Surface calibration

theorem vec4_ground : vec4 (1 : ℕ) 2 3 4 2 = 3 := rfl
theorem vec4_mutant : vec4 (1 : ℕ) 2 3 4 2 ≠ 4 := by decide

theorem hyperplane4D_ground :
    vec4 (1 / 2 : ℝ) (1 / 2) (1 / 2) (1 / 2) ∈ hyperplane4D (vec4 1 1 1 1) 2 := by
  have h : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  simp only [hyperplane4D, Set.mem_ofPred_eq, h, Finset.mem_insert, Finset.mem_singleton,
    Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, vec4]
  norm_num
theorem hyperplane4D_mutant :
    vec4 (0 : ℝ) 0 0 0 ∉ hyperplane4D (vec4 1 1 1 1) 2 := by
  have h : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  simp only [hyperplane4D, Set.mem_ofPred_eq, h, Finset.mem_insert, Finset.mem_singleton,
    Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, vec4]
  norm_num

theorem openCube4D_ground :
    vec4 (1 / 2 : ℝ) (1 / 2) (1 / 2) (1 / 2) ∈ OpenCube4D (vec4 0 0 0 0) := by
  intro i; fin_cases i <;> simp [vec4] <;> norm_num
theorem openCube4D_mutant :
    vec4 (0 : ℝ) 0 0 0 ∉ OpenCube4D (vec4 0 0 0 0) := by
  intro h; have := (h 0).1; simp [vec4] at this

theorem meets4D_ground : Meets4D (vec4 1 1 1 1) 2 (vec4 0 0 0 0) :=
  ⟨vec4 (1 / 2) (1 / 2) (1 / 2) (1 / 2), ⟨hyperplane4D_ground, openCube4D_ground⟩⟩
theorem meets4D_mutant : ¬ Meets4D (vec4 1 1 1 1) 0 (vec4 0 0 0 0) := by
  rintro ⟨p, hp, hq⟩
  have h : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  simp only [hyperplane4D, Set.mem_ofPred_eq, h, Finset.mem_insert, Finset.mem_singleton,
    Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, vec4] at hp
  have b0 := hq 0; have b1 := hq 1; have b2 := hq 2; have b3 := hq 3
  simp only [vec4, Nat.cast_zero] at b0 b1 b2 b3
  linarith

theorem isNormal4D_ground : IsNormal4D (vec4 1 0 0 0) := by
  intro h; have := congrFun h 0; norm_num [vec4] at this
theorem isNormal4D_mutant : ¬ IsNormal4D (vec4 0 0 0 0) := by
  intro h; apply h; funext i; fin_cases i <;> rfl

theorem tupleToCell4D_ground : tupleToCell4D (1, 2, 3, 4) 3 = 4 := rfl
theorem tupleToCell4D_mutant : tupleToCell4D (1, 2, 3, 4) 3 ≠ 3 := by decide

theorem cells4D_ground : vec4 0 0 0 0 ∈ cells4D 1 :=
  mem_cells4D.2 fun i => by fin_cases i <;> decide
theorem cells4D_mutant : vec4 1 0 0 0 ∉ cells4D 1 := by
  intro h; have := (mem_cells4D.1 h) 0; simp [vec4] at this

theorem cutSet4D_ground : vec4 0 0 0 0 ∈ cutSet4D 1 (vec4 1 1 1 1) 2 := by
  classical
  simp only [cutSet4D, Finset.mem_filter]
  exact ⟨cells4D_ground, meets4D_ground⟩
theorem cutSet4D_mutant : vec4 0 0 0 0 ∉ cutSet4D 1 (vec4 1 1 1 1) 0 := by
  classical
  simp only [cutSet4D, Finset.mem_filter, not_and]
  intro _; exact meets4D_mutant

theorem cutCount4D_ground : cutCount4D 3 (vec4 1 2 2 2) (21 / 2) = 63 :=
  cutCount4D_tilted_surprise_three.1
theorem cutCount4D_mutant : cutCount4D 3 (vec4 1 2 2 2) (21 / 2) ≠ 62 := by
  rw [cutCount4D_ground]; decide

theorem maxCutCount4D_ground : maxCutCount4D 3 = 63 := maxCutCount4D_three
theorem maxCutCount4D_mutant : maxCutCount4D 3 ≠ 62 := by
  rw [maxCutCount4D_ground]; decide

end

end CheeseCutM
