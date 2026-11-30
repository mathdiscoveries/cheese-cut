/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CheeseCutM.MaxLeanCaseI
public import CheeseCutM.MaxLeanII1

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Case II-1 (`N ≤ 0`, `E ≥ 1`) for Unconditional Theorem A (`n ≥ 33`)

Weighted-average `(S1)` pincer closing Case II-1 uniformly for all `n ≥ 33`.
-/

@[expose] public section

namespace CheeseCutM

noncomputable section

/-! ### Case II-1 (`E ≥ 1`) for all `n ≥ 33` -/

private lemma caseII1_pos_ge_33 {n B1v B2v B3v : ℕ} (hn : 33 ≤ n)
    {u w d2 X phi sh sr t g1 g2 g3 Gamma1 Gamma2 Gamma3 : ℝ}
    {eps1 eps2 eps3 z1 z2 z3 E Q b k1' k2 k3' : ℝ}
    (hu : 0 < u) (hw : 0 < w) (hcone : u + 2 * w ≤ 3 * rad n) (hr_lt : rad n < 0.0872)
    (hsr_ge : 5.7445 ≤ sr) (hsr_sq : sr ^ 2 = (n : ℝ)) (hsr_pos : 0 < sr)
    (hn_pos : (0 : ℝ) < (n : ℝ)) (hX_pos : 0 < X) (ht0 : 0 < t) (hX_tsr : X = t * sr)
    (hd2_def : d2 = u + w) (hd2_pos : 0 < d2) (hX_def : X = (n : ℝ) * d2)
    (hphi0 : 0 ≤ phi) (hphi_hi : phi ≤ 1 / 3)
    (hsh_def : sh = 1 + 3 * phi ^ 2) (hsh_lo : 1 ≤ sh) (hsh_hi : sh ≤ 4 / 3)
    (hs1_phi : s1 u w = 2 / 3 + (1 - phi) * d2 / 2)
    (hs2_phi : s2 u w = 2 / 3 + phi * d2)
    (hs3_phi : s3 u w = 2 / 3 - (1 + phi) * d2 / 2)
    (hs2_hi : s2 u w ≤ 0.7103) (hs3_lo : 0.5794 ≤ s3 u w)
    (hs1_pos : 0 < s1 u w) (hs2_pos : 0 < s2 u w) (hs3_pos : 0 < s3 u w)
    (hs2_lt_s1 : s2 u w < s1 u w)
    (hg1_phi : g1 = 3 * (1 - phi) * X / (2 * s1 u w))
    (hg2_phi : g2 = 3 * phi * X / s2 u w)
    (hg3_phi : g3 = -3 * (1 + phi) * X / (2 * s3 u w))
    (hg3_cap : -2.819 * sr ≤ g3)
    (hGam2_def : Gamma2 = ((n : ℝ) - 4) + g2)
    (hGam3_def : Gamma3 = ((n : ℝ) - 4) + g3)
    (heps1_lo : 0 ≤ eps1) (heps2_lo : 0 ≤ eps2) (heps2_hi : eps2 < 1) (heps3_lo : 0 ≤ eps3)
    (hb_def : b = eps1 + eps3) (hb0 : 0 ≤ b) (hb2 : b ≤ 2)
    (hk1'_def : k1' = s1 u w / d2) (hk2_def : k2 = s2 u w / d2) (hk3'_def : k3' = s3 u w / d2)
    (hk1'_sr : k1' = s1 u w * (sr / t)) (hk2_sr : k2 = s2 u w * (sr / t))
    (hk3'_sr : k3' = s3 u w * (sr / t)) (hk3_sq : k3' ^ 2 ≤ 2 * (n : ℝ))
    (hGamma_lin : 2 * (Gamma3 + 1) * b ≤
      2 * ((Gamma1 + 1) * eps1 + (Gamma3 + 1) * eps3))
    (hsq_nn : 0 ≤ eps1 ^ 2 + eps2 ^ 2 + eps3 ^ 2)
    (hz1_def : z1 = s1 u w / w * eps1) (hz2_def : z2 = s2 u w / d2 * eps2)
    (hz3_def : z3 = s3 u w / u * eps3)
    (hE1 : 1 ≤ E) (hQ_p : 3.375 * sh * X ^ 2 + 6 * E ≤ Q)
    (hE_p : E ≤ (27 / 8 + 27 / 16 * d2 + 2.915 * d2 ^ 2) * sh * X ^ 2 / (n : ℝ))
    (hS1_1 : Q + 2 * g1 - 4 +
        (2 * ((Gamma1 + 1) * eps1 + (Gamma2 + 1) * eps2 + (Gamma3 + 1) * eps3) +
          (eps1 ^ 2 + eps2 ^ 2 + eps3 ^ 2)) + 2 * eps1 - z1 ^ 2 - 4 * z1 - piMax n ≤
        4 * (((B1v + B2v + B3v : ℕ) : ℝ) - (Tstar n : ℝ)))
    (hS1_2 : Q + 2 * g2 - 4 +
        (2 * ((Gamma1 + 1) * eps1 + (Gamma2 + 1) * eps2 + (Gamma3 + 1) * eps3) +
          (eps1 ^ 2 + eps2 ^ 2 + eps3 ^ 2)) + 2 * eps2 - z2 ^ 2 - 4 * z2 - piMax n ≤
        4 * (((B1v + B2v + B3v : ℕ) : ℝ) - (Tstar n : ℝ)))
    (hS1_3 : Q + 2 * g3 - 4 +
        (2 * ((Gamma1 + 1) * eps1 + (Gamma2 + 1) * eps2 + (Gamma3 + 1) * eps3) +
          (eps1 ^ 2 + eps2 ^ 2 + eps3 ^ 2)) + 2 * eps3 - z3 ^ 2 - 4 * z3 - piMax n ≤
        4 * (((B1v + B2v + B3v : ℕ) : ℝ) - (Tstar n : ℝ))) :
    D n ≤ B1v + B2v + B3v := by
  have hd2_p : d2 ≤ 0.1744 := by
    have huw : u ≤ w := by
      have h2 : 0 ≤ phi * d2 := mul_nonneg hphi0 hd2_pos.le
      have hs2' : s2 u w = 2 / 3 + (w - u) / 3 := by unfold s2 x2; ring
      linarith only [h2, hs2_phi, hs2']
    linarith only [hd2_def, huw, hcone, hr_lt]
  have hs1_p : s1 u w ≤ 0.7539 := by
    rw [hs1_phi]; nlinarith only [hphi0, hd2_pos, hd2_p]
  have hE_t : 1 ≤ 3.76 * sh * t ^ 2 := by
    have h1 : 27 / 8 + 27 / 16 * d2 + 2.915 * d2 ^ 2 ≤ 3.76 := by nlinarith only [hd2_pos, hd2_p]
    have hshX2 : sh * X ^ 2 / (n : ℝ) = sh * t ^ 2 := by
      rw [hX_tsr, ← hsr_sq]; field_simp [ne_of_gt hsr_pos]
    have h2 : (27 / 8 + 27 / 16 * d2 + 2.915 * d2 ^ 2) * (sh * t ^ 2) ≤ 3.76 * (sh * t ^ 2) :=
      mul_le_mul_of_nonneg_right h1 (mul_nonneg (by linarith only [hsh_lo]) (sq_nonneg t))
    have hrw : (27 / 8 + 27 / 16 * d2 + 2.915 * d2 ^ 2) * sh * X ^ 2 / (n : ℝ) =
        (27 / 8 + 27 / 16 * d2 + 2.915 * d2 ^ 2) * (sh * t ^ 2) := by
      rw [← hshX2]; ring
    have hrw2 : 3.76 * (sh * t ^ 2) = 3.76 * sh * t ^ 2 := by ring
    linarith only [hE1, hE_p, hrw, h2, hrw2]
  have hk1_sq : k1' ^ 2 ≤ 2 * (n : ℝ) + 4 * X := by
    have h1 := mul_le_mul_of_nonneg_left hE_p (sq_nonneg k1')
    have h2 : k1' ^ 2 * ((27 / 8 + 27 / 16 * d2 + 2.915 * d2 ^ 2) * sh * X ^ 2 / (n : ℝ)) =
        (n : ℝ) * ((2 / 3 + (1 - phi) * d2 / 2) ^ 2 * (1 + 3 * phi ^ 2) *
          (27 / 8 + 27 / 16 * d2 + 2.915 * d2 ^ 2)) := by
      rw [hk1'_def, hs1_phi, hsh_def, hX_def]; field_simp [ne_of_gt hd2_pos, ne_of_gt hn_pos]
    have hp := poly_k1E_pos hphi0 hphi_hi hd2_pos.le hd2_p
    have h3' := mul_le_mul_of_nonneg_left hp hn_pos.le
    have h4 : (n : ℝ) * (2 + 4 * d2) = 2 * (n : ℝ) + 4 * X := by rw [hX_def]; ring
    nlinarith only [h1, h2, h3', h4, hE1, sq_nonneg k1']
  have hk2_sq : k2 ^ 2 ≤ 2 * (n : ℝ) + 4 * X := by
    have h1 : k2 ≤ k1' := by rw [hk2_def, hk1'_def]; exact div_le_div_of_nonneg_right hs2_lt_s1.le hd2_pos.le
    have h2 : 0 ≤ k2 := by rw [hk2_def]; exact div_nonneg hs2_pos.le hd2_pos.le
    nlinarith only [h1, h2, hk1_sq]
  have hg2_nn : 0 ≤ g2 := by rw [hg2_phi]; exact div_nonneg (by nlinarith only [hphi0, hX_pos]) hs2_pos.le
  have hg3_lin : -3.452 * X ≤ g3 := by
    rw [hg3_phi, le_div_iff₀ (by positivity)]
    nlinarith only [hphi_hi, hX_pos, hs3_lo]
  have hg3_min : -min (3.452 * X) (2.819 * sr) ≤ g3 := by
    rcases le_total (3.452 * X) (2.819 * sr) with h | h
    · rw [min_eq_left h]; linarith only [hg3_lin]
    · rw [min_eq_right h]; linarith only [hg3_cap]
  rcases le_total (eps1 / w) (eps3 / u) with h13 | h31
  · -- Pair 1, φ ≥ 0 (w = 0.78)
    have hz1_le : z1 ≤ k1' * b := by
      rw [hz1_def, hk1'_def, hb_def]
      have hdiv : eps1 / w ≤ (eps1 + eps3) / d2 := by
        rw [div_le_div_iff₀ hw hd2_pos, hd2_def]
        have hm := (div_le_div_iff₀ hw hu).1 h13
        linarith only [hm]
      have hmul := mul_le_mul_of_nonneg_left hdiv hs1_pos.le
      have hL : s1 u w * (eps1 / w) = s1 u w / w * eps1 := by ring
      have hR : s1 u w * ((eps1 + eps3) / d2) = s1 u w / d2 * (eps1 + eps3) := by ring
      linarith only [hmul, hL, hR]
    have hz1_nn : 0 ≤ z1 := by rw [hz1_def]; exact mul_nonneg (div_nonneg hs1_pos.le hw.le) heps1_lo
    have hcomb : 0.78 * (Q + 2 * g2 - 4 +
          (2 * ((Gamma1 + 1) * eps1 + (Gamma2 + 1) * eps2 + (Gamma3 + 1) * eps3) +
            (eps1 ^ 2 + eps2 ^ 2 + eps3 ^ 2)) + 2 * eps2 - z2 ^ 2 - 4 * z2) +
        0.22 * (Q + 2 * g1 - 4 +
          (2 * ((Gamma1 + 1) * eps1 + (Gamma2 + 1) * eps2 + (Gamma3 + 1) * eps3) +
            (eps1 ^ 2 + eps2 ^ 2 + eps3 ^ 2)) + 2 * eps1 - z1 ^ 2 - 4 * z1) - piMax n ≤
        4 * (((B1v + B2v + B3v : ℕ) : ℝ) - (Tstar n : ℝ)) := by
      linarith only [hS1_2, hS1_1]
    have hqa := concave_quad_min (eps := eps2) (e := 1)
      (A := 2 * Gamma2 + 3.56 - 3.12 * k2) (B := 0.78 * k2 ^ 2) heps2_lo heps2_hi.le (by positivity)
    have hqb := concave_quad_min (eps := b) (e := 2)
      (A := 2 * (Gamma3 + 1) - 0.88 * k1') (B := 0.22 * k1' ^ 2) hb0 hb2 (by positivity)
    have hg1_lb : 0.583 * X ≤ 0.44 * g1 := by
      rw [hg1_phi]
      have h1 : 0.583 * (2 * s1 u w) ≤ 0.44 * (3 * (1 - phi)) := by nlinarith only [hs1_p, hphi_hi]
      have h2 := mul_le_mul_of_nonneg_right h1 hX_pos.le
      have h3 : 0.583 * X ≤ 0.44 * (3 * (1 - phi) * X / (2 * s1 u w)) := by
        rw [show 0.44 * (3 * (1 - phi) * X / (2 * s1 u w)) =
          0.44 * (3 * (1 - phi)) * X / (2 * s1 u w) by ring,
          le_div_iff₀ (by positivity)]
        linarith only [h2]
      exact h3
    have hca_ge : 0.44 * sr ^ 2 - 4.44 - 3.12 * X - 2.2162 * (sr / t) ≤
        1 * (2 * Gamma2 + 3.56 - 3.12 * k2 - 0.78 * k2 ^ 2 * 1) := by
      have hk2_ub : 3.12 * k2 ≤ 2.2162 * (sr / t) := by
        rw [hk2_sr]; nlinarith only [hs2_hi, div_nonneg hsr_pos.le ht0.le]
      rw [hsr_sq, hGam2_def]; linarith only [hg2_nn, hk2_sq, hk2_ub]
    have hcb_ge : 1.12 * sr ^ 2 - 6 + 2 * (-min (3.452 * X) (2.819 * sr)) - 1.76 * X -
          0.6635 * (sr / t) ≤
        2 * (Gamma3 + 1) - 0.88 * k1' - 0.22 * k1' ^ 2 * 2 := by
      have hk1_ub : 0.88 * k1' ≤ 0.6635 * (sr / t) := by
        rw [hk1'_sr]; nlinarith only [hs1_p, div_nonneg hsr_pos.le ht0.le]
      rw [hsr_sq, hGam3_def]; linarith only [hg3_min, hk1_sq, hk1_ub]
    have hnum := num_II1_1p hsr_ge ht0 hsh_lo hsh_hi hE_t
    dsimp only at hnum
    rw [← hX_tsr] at hnum
    apply ge_D_of_psi_gt_one_univ (by omega) _ hnum
    have hz2_eq : z2 = k2 * eps2 := by rw [hz2_def, hk2_def]
    have hz1_sq : z1 ^ 2 ≤ (k1' * b) ^ 2 := by nlinarith only [hz1_nn, hz1_le]
    have hma : min 0 (0.44 * sr ^ 2 - 4.44 - 3.12 * X - 2.2162 * (sr / t)) ≤
        min 0 (1 * (2 * Gamma2 + 3.56 - 3.12 * k2 - 0.78 * k2 ^ 2 * 1)) :=
      min_le_min_left 0 hca_ge
    have hmb : min 0 (2 * (1.12 * sr ^ 2 - 6 + 2 * (-min (3.452 * X) (2.819 * sr)) - 1.76 * X -
          0.6635 * (sr / t))) ≤
        min 0 (2 * (2 * (Gamma3 + 1) - 0.88 * k1' - 0.22 * k1' ^ 2 * 2)) :=
      min_le_min_left 0 (by linarith only [hcb_ge])
    have hqa' : eps2 * (2 * Gamma2 + 3.56 - 3.12 * k2 - 0.78 * k2 ^ 2 * eps2) =
        2 * (Gamma2 + 1) * eps2 + 1.56 * eps2 - 0.78 * z2 ^ 2 - 3.12 * z2 := by rw [hz2_eq]; ring
    have hqb' : b * (2 * (Gamma3 + 1) - 0.88 * k1' - 0.22 * k1' ^ 2 * b) =
        2 * (Gamma3 + 1) * b - 0.22 * (k1' * b) ^ 2 - 0.88 * (k1' * b) := by ring
    linarith only [hcomb, hQ_p, hE1, hg2_nn, hg1_lb, hGamma_lin, hsq_nn, heps1_lo,
      hz1_le, hz1_sq, hqa, hqb, hqa', hqb', hma, hmb]
  · -- Pair 3, φ ≥ 0 (w = 0.75)
    have hz3_le : z3 ≤ k3' * b := by
      rw [hz3_def, hk3'_def, hb_def]
      have hdiv : eps3 / u ≤ (eps1 + eps3) / d2 := by
        rw [div_le_div_iff₀ hu hd2_pos, hd2_def]
        have hm := (div_le_div_iff₀ hu hw).1 h31
        linarith only [hm]
      have hmul := mul_le_mul_of_nonneg_left hdiv hs3_pos.le
      have hL : s3 u w * (eps3 / u) = s3 u w / u * eps3 := by ring
      have hR : s3 u w * ((eps1 + eps3) / d2) = s3 u w / d2 * (eps1 + eps3) := by ring
      linarith only [hmul, hL, hR]
    have hz3_nn : 0 ≤ z3 := by rw [hz3_def]; exact mul_nonneg (div_nonneg hs3_pos.le hu.le) heps3_lo
    have hcomb : 0.75 * (Q + 2 * g2 - 4 +
          (2 * ((Gamma1 + 1) * eps1 + (Gamma2 + 1) * eps2 + (Gamma3 + 1) * eps3) +
            (eps1 ^ 2 + eps2 ^ 2 + eps3 ^ 2)) + 2 * eps2 - z2 ^ 2 - 4 * z2) +
        0.25 * (Q + 2 * g3 - 4 +
          (2 * ((Gamma1 + 1) * eps1 + (Gamma2 + 1) * eps2 + (Gamma3 + 1) * eps3) +
            (eps1 ^ 2 + eps2 ^ 2 + eps3 ^ 2)) + 2 * eps3 - z3 ^ 2 - 4 * z3) - piMax n ≤
        4 * (((B1v + B2v + B3v : ℕ) : ℝ) - (Tstar n : ℝ)) := by
      linarith only [hS1_2, hS1_3]
    have hqa := concave_quad_min (eps := eps2) (e := 1)
      (A := 2 * Gamma2 + 3.5 - 3 * k2) (B := 0.75 * k2 ^ 2) heps2_lo heps2_hi.le (by positivity)
    have hqb := concave_quad_min (eps := b) (e := 2)
      (A := 2 * (Gamma3 + 1) - k3') (B := 0.25 * k3' ^ 2) hb0 hb2 (by positivity)
    have hca_ge : 0.5 * sr ^ 2 - 4.5 - 3 * X - 2.131 * (sr / t) ≤
        1 * (2 * Gamma2 + 3.5 - 3 * k2 - 0.75 * k2 ^ 2 * 1) := by
      have hk2_ub : 3 * k2 ≤ 2.131 * (sr / t) := by
        rw [hk2_sr]; nlinarith only [hs2_hi, div_nonneg hsr_pos.le ht0.le]
      rw [hsr_sq, hGam2_def]; linarith only [hg2_nn, hk2_sq, hk2_ub]
    have hcb_ge : sr ^ 2 - 6 + 2 * (-min (3.452 * X) (2.819 * sr)) - 0.667 * (sr / t) ≤
        2 * (Gamma3 + 1) - k3' - 0.25 * k3' ^ 2 * 2 := by
      have hs3_le23 : s3 u w ≤ 2 / 3 := by rw [hs3_phi]; nlinarith only [hphi0, hd2_pos]
      have hk3_ub : k3' ≤ 0.667 * (sr / t) := by
        rw [hk3'_sr]; nlinarith only [hs3_le23, div_nonneg hsr_pos.le ht0.le]
      rw [hsr_sq, hGam3_def]; linarith only [hg3_min, hk3_sq, hk3_ub]
    have hnum := num_II1_3p hsr_ge ht0 hsh_lo hsh_hi hE_t
    dsimp only at hnum
    rw [← hX_tsr] at hnum
    apply ge_D_of_psi_gt_one_univ (by omega) _ hnum
    have hz2_eq : z2 = k2 * eps2 := by rw [hz2_def, hk2_def]
    have hz3_sq : z3 ^ 2 ≤ (k3' * b) ^ 2 := by nlinarith only [hz3_nn, hz3_le]
    have hma := min_le_min_left (0 : ℝ) hca_ge
    have hmb : min 0 (2 * (sr ^ 2 - 6 + 2 * (-min (3.452 * X) (2.819 * sr)) - 0.667 * (sr / t))) ≤
        min 0 (2 * (2 * (Gamma3 + 1) - k3' - 0.25 * k3' ^ 2 * 2)) :=
      min_le_min_left 0 (by linarith only [hcb_ge])
    have hqa' : eps2 * (2 * Gamma2 + 3.5 - 3 * k2 - 0.75 * k2 ^ 2 * eps2) =
        2 * (Gamma2 + 1) * eps2 + 1.5 * eps2 - 0.75 * z2 ^ 2 - 3 * z2 := by rw [hz2_eq]; ring
    have hqb' : b * (2 * (Gamma3 + 1) - k3' - 0.25 * k3' ^ 2 * b) =
        2 * (Gamma3 + 1) * b - 0.25 * (k3' * b) ^ 2 - (k3' * b) := by ring
    linarith only [hcomb, hQ_p, hE1, hg2_nn, hg3_min, hGamma_lin, hsq_nn, heps3_lo,
      hz3_le, hz3_sq, hqa, hqb, hqa', hqb', hma, hmb]

private lemma caseII1_neg_ge_33 {n B1v B2v B3v : ℕ} (hn : 33 ≤ n)
    {u w d2 X phi sh sr t g1 g2 g3 Gamma1 Gamma2 Gamma3 : ℝ}
    {eps1 eps2 eps3 z1 z2 z3 E Q b k1' k2 k3' : ℝ}
    (hu : 0 < u) (hw : 0 < w)
    (hsr_ge : 5.7445 ≤ sr) (hsr_sq : sr ^ 2 = (n : ℝ)) (hsr_pos : 0 < sr)
    (hn_pos : (0 : ℝ) < (n : ℝ)) (hX_pos : 0 < X) (ht0 : 0 < t) (hX_tsr : X = t * sr)
    (hd2_def : d2 = u + w) (hd2_pos : 0 < d2) (hd2_tsr : d2 = t / sr) (hd2_hi : d2 ≤ 0.2616)
    (hX_def : X = (n : ℝ) * d2)
    (hphi_lo : -1 / 3 ≤ phi) (hphi0 : phi < 0)
    (hsh_def : sh = 1 + 3 * phi ^ 2) (hsh_lo : 1 ≤ sh) (hsh_hi : sh ≤ 4 / 3)
    (hs1_phi : s1 u w = 2 / 3 + (1 - phi) * d2 / 2)
    (hs2_phi : s2 u w = 2 / 3 + phi * d2)
    (hs3_phi : s3 u w = 2 / 3 - (1 + phi) * d2 / 2)
    (hs1_hi : s1 u w ≤ 0.8411) (hs3_lo : 0.5794 ≤ s3 u w)
    (hs1_pos : 0 < s1 u w) (hs2_pos : 0 < s2 u w) (hs3_pos : 0 < s3 u w)
    (hs3_lt_s2 : s3 u w < s2 u w)
    (hg1_phi : g1 = 3 * (1 - phi) * X / (2 * s1 u w))
    (hg2_phi : g2 = 3 * phi * X / s2 u w)
    (hg3_phi : g3 = -3 * (1 + phi) * X / (2 * s3 u w))
    (hg3_cap : -2.819 * sr ≤ g3)
    (hGam2_def : Gamma2 = ((n : ℝ) - 4) + g2)
    (hGam3_def : Gamma3 = ((n : ℝ) - 4) + g3)
    (heps1_lo : 0 ≤ eps1) (heps2_lo : 0 ≤ eps2) (heps2_hi : eps2 < 1) (heps3_lo : 0 ≤ eps3)
    (hb_def : b = eps1 + eps3) (hb0 : 0 ≤ b) (hb2 : b ≤ 2)
    (hk1'_def : k1' = s1 u w / d2) (hk2_def : k2 = s2 u w / d2) (hk3'_def : k3' = s3 u w / d2)
    (hk1'_sr : k1' = s1 u w * (sr / t)) (hk2_sr : k2 = s2 u w * (sr / t))
    (hk3'_sr : k3' = s3 u w * (sr / t)) (hk3_sq : k3' ^ 2 ≤ 2 * (n : ℝ))
    (hGamma_lin : 2 * (Gamma3 + 1) * b ≤
      2 * ((Gamma1 + 1) * eps1 + (Gamma3 + 1) * eps3))
    (hsq_nn : 0 ≤ eps1 ^ 2 + eps2 ^ 2 + eps3 ^ 2)
    (hz1_def : z1 = s1 u w / w * eps1) (hz2_def : z2 = s2 u w / d2 * eps2)
    (hz3_def : z3 = s3 u w / u * eps3)
    (hE1 : 1 ≤ E) (hQ_m : (3.375 - 6.75 * d2 + 7.71 * d2 ^ 2) * sh * X ^ 2 + 6 * E ≤ Q)
    (hE_m : E ≤ (27 / 8 + 2.915 * d2 ^ 2) * sh * X ^ 2 / (n : ℝ))
    (hS1_1 : Q + 2 * g1 - 4 +
        (2 * ((Gamma1 + 1) * eps1 + (Gamma2 + 1) * eps2 + (Gamma3 + 1) * eps3) +
          (eps1 ^ 2 + eps2 ^ 2 + eps3 ^ 2)) + 2 * eps1 - z1 ^ 2 - 4 * z1 - piMax n ≤
        4 * (((B1v + B2v + B3v : ℕ) : ℝ) - (Tstar n : ℝ)))
    (hS1_2 : Q + 2 * g2 - 4 +
        (2 * ((Gamma1 + 1) * eps1 + (Gamma2 + 1) * eps2 + (Gamma3 + 1) * eps3) +
          (eps1 ^ 2 + eps2 ^ 2 + eps3 ^ 2)) + 2 * eps2 - z2 ^ 2 - 4 * z2 - piMax n ≤
        4 * (((B1v + B2v + B3v : ℕ) : ℝ) - (Tstar n : ℝ)))
    (hS1_3 : Q + 2 * g3 - 4 +
        (2 * ((Gamma1 + 1) * eps1 + (Gamma2 + 1) * eps2 + (Gamma3 + 1) * eps3) +
          (eps1 ^ 2 + eps2 ^ 2 + eps3 ^ 2)) + 2 * eps3 - z3 ^ 2 - 4 * z3 - piMax n ≤
        4 * (((B1v + B2v + B3v : ℕ) : ℝ) - (Tstar n : ℝ))) :
    D n ≤ B1v + B2v + B3v := by
  have hs2_le23 : s2 u w ≤ 2 / 3 := by rw [hs2_phi]; nlinarith only [hphi0, hd2_pos]
  have hE_t : 1 ≤ (3.375 + 2.915 * d2 ^ 2) * sh * t ^ 2 := by
    have hshX2 : sh * X ^ 2 / (n : ℝ) = sh * t ^ 2 := by
      rw [hX_tsr, ← hsr_sq]; field_simp [ne_of_gt hsr_pos]
    have hrw : (27 / 8 + 2.915 * d2 ^ 2) * sh * X ^ 2 / (n : ℝ) =
        (3.375 + 2.915 * d2 ^ 2) * sh * t ^ 2 := by
      calc (27 / 8 + 2.915 * d2 ^ 2) * sh * X ^ 2 / (n : ℝ)
          = (3.375 + 2.915 * d2 ^ 2) * (sh * X ^ 2 / (n : ℝ)) := by ring
        _ = (3.375 + 2.915 * d2 ^ 2) * sh * t ^ 2 := by rw [hshX2]; ring
    linarith only [hE1, hE_m, hrw]
  have hk2_sq : k2 ^ 2 ≤ 2 * (n : ℝ) + 4.2 * phi * X := by
    have h1 := mul_le_mul_of_nonneg_left hE_m (sq_nonneg k2)
    have h2 : k2 ^ 2 * ((27 / 8 + 2.915 * d2 ^ 2) * sh * X ^ 2 / (n : ℝ)) =
        (n : ℝ) * ((2 / 3 + phi * d2) ^ 2 * (1 + 3 * phi ^ 2) * (27 / 8 + 2.915 * d2 ^ 2)) := by
      rw [hk2_def, hs2_phi, hsh_def, hX_def]; field_simp [ne_of_gt hd2_pos, ne_of_gt hn_pos]
    have hp := poly_k2E_neg hphi_lo hphi0.le hd2_pos.le hd2_hi
    have h3' := mul_le_mul_of_nonneg_left hp hn_pos.le
    have h4 : (n : ℝ) * (2 + 4.2 * phi * d2) = 2 * (n : ℝ) + 4.2 * phi * X := by rw [hX_def]; ring
    nlinarith only [h1, h2, h3', h4, hE1, sq_nonneg k2]
  have hk1_sq : k1' ^ 2 ≤ 2 * (n : ℝ) + 5.3 * X := by
    have h1 := mul_le_mul_of_nonneg_left hE_m (sq_nonneg k1')
    have h2 : k1' ^ 2 * ((27 / 8 + 2.915 * d2 ^ 2) * sh * X ^ 2 / (n : ℝ)) =
        (n : ℝ) * ((2 / 3 + (1 - phi) * d2 / 2) ^ 2 * (1 + 3 * phi ^ 2) *
          (27 / 8 + 2.915 * d2 ^ 2)) := by
      rw [hk1'_def, hs1_phi, hsh_def, hX_def]; field_simp [ne_of_gt hd2_pos, ne_of_gt hn_pos]
    have hp := poly_k1E_neg hphi_lo hphi0.le hd2_pos.le hd2_hi
    have h3' := mul_le_mul_of_nonneg_left hp hn_pos.le
    have h4 : (n : ℝ) * (2 + 5.3 * d2) = 2 * (n : ℝ) + 5.3 * X := by rw [hX_def]; ring
    nlinarith only [h1, h2, h3', h4, hE1, sq_nonneg k1']
  have hg2_phi_lb : 5.1778 * (phi * X) ≤ g2 := by
    rw [hg2_phi, le_div_iff₀ hs2_pos]
    have hs2_lo : 0.5794 ≤ s2 u w := le_trans hs3_lo hs3_lt_s2.le
    have hphiX : phi * X ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hphi0.le hX_pos.le
    have h1 := mul_le_mul_of_nonpos_left hs2_lo (show 5.1778 * (phi * X) ≤ 0 by linarith only [hphiX])
    linarith only [h1, hphiX]
  have hg3_lin : -2.589 * X ≤ g3 := by
    rw [hg3_phi, le_div_iff₀ (by positivity)]
    nlinarith only [hphi0, hX_pos, hs3_lo]
  have hg3_min : -min (2.589 * X) (2.819 * sr) ≤ g3 := by
    rcases le_total (2.589 * X) (2.819 * sr) with h | h
    · rw [min_eq_left h]; linarith only [hg3_lin]
    · rw [min_eq_right h]; linarith only [hg3_cap]
  rcases le_total (eps1 / w) (eps3 / u) with h13 | h31
  · -- Pair 1, φ < 0 (w = 0.78)
    have hz1_le : z1 ≤ k1' * b := by
      rw [hz1_def, hk1'_def, hb_def]
      have hdiv : eps1 / w ≤ (eps1 + eps3) / d2 := by
        rw [div_le_div_iff₀ hw hd2_pos, hd2_def]
        have hm := (div_le_div_iff₀ hw hu).1 h13
        linarith only [hm]
      have hmul := mul_le_mul_of_nonneg_left hdiv hs1_pos.le
      have hL : s1 u w * (eps1 / w) = s1 u w / w * eps1 := by ring
      have hR : s1 u w * ((eps1 + eps3) / d2) = s1 u w / d2 * (eps1 + eps3) := by ring
      linarith only [hmul, hL, hR]
    have hz1_nn : 0 ≤ z1 := by rw [hz1_def]; exact mul_nonneg (div_nonneg hs1_pos.le hw.le) heps1_lo
    have hcomb : 0.78 * (Q + 2 * g2 - 4 +
          (2 * ((Gamma1 + 1) * eps1 + (Gamma2 + 1) * eps2 + (Gamma3 + 1) * eps3) +
            (eps1 ^ 2 + eps2 ^ 2 + eps3 ^ 2)) + 2 * eps2 - z2 ^ 2 - 4 * z2) +
        0.22 * (Q + 2 * g1 - 4 +
          (2 * ((Gamma1 + 1) * eps1 + (Gamma2 + 1) * eps2 + (Gamma3 + 1) * eps3) +
            (eps1 ^ 2 + eps2 ^ 2 + eps3 ^ 2)) + 2 * eps1 - z1 ^ 2 - 4 * z1) - piMax n ≤
        4 * (((B1v + B2v + B3v : ℕ) : ℝ) - (Tstar n : ℝ)) := by
      linarith only [hS1_2, hS1_1]
    have hqa := concave_quad_min (eps := eps2) (e := 1)
      (A := 2 * Gamma2 + 3.56 - 3.12 * k2) (B := 0.78 * k2 ^ 2) heps2_lo heps2_hi.le (by positivity)
    have hqb := concave_quad_min (eps := b) (e := 2)
      (A := 2 * (Gamma3 + 1) - 0.88 * k1') (B := 0.22 * k1' ^ 2) hb0 hb2 (by positivity)
    have hbase_g : -1.908 * X ≤ 1.56 * g2 + 0.44 * g1 := by
      have hg1_lb : 0.7846 * X ≤ 0.44 * g1 := by
        rw [hg1_phi]
        have h1 : 0.7846 * (2 * s1 u w) ≤ 0.44 * (3 * (1 - phi)) := by
          nlinarith only [hs1_hi, hphi0]
        have h2 := mul_le_mul_of_nonneg_right h1 hX_pos.le
        rw [show 0.44 * (3 * (1 - phi) * X / (2 * s1 u w)) =
          0.44 * (3 * (1 - phi)) * X / (2 * s1 u w) by ring,
          le_div_iff₀ (by positivity)]
        linarith only [h2]
      have hg2_lb : -2.6925 * X ≤ 1.56 * g2 := by
        have hpx : -(1 / 3) * X ≤ phi * X := by nlinarith only [hphi_lo, hX_pos]
        linarith only [hg2_phi_lb, hpx, hX_pos]
      linarith only [hg1_lb, hg2_lb, hX_pos]
    have hca_ge : 0.44 * sr ^ 2 - 4.44 - 2.360 * X - 2.080 * (sr / t) ≤
        1 * (2 * Gamma2 + 3.56 - 3.12 * k2 - 0.78 * k2 ^ 2 * 1) := by
      have hk2_ub : 3.12 * k2 ≤ 2.080 * (sr / t) := by
        rw [hk2_sr]; nlinarith only [hs2_le23, div_nonneg hsr_pos.le ht0.le]
      have hphi_term : -2.360 * X ≤ 2 * g2 - 0.78 * (4.2 * phi * X) := by
        have hpx : -(1 / 3) * X ≤ phi * X := by nlinarith only [hphi_lo, hX_pos]
        have hrw : 4.2 * phi * X = 4.2 * (phi * X) := by ring
        linarith only [hg2_phi_lb, hpx, hrw, hX_pos]
      rw [hsr_sq, hGam2_def]; linarith only [hphi_term, hk2_sq, hk2_ub]
    have hcb_ge : 1.12 * sr ^ 2 - 6 + 2 * (-min (2.589 * X) (2.819 * sr)) - 2.332 * X -
          0.7402 * (sr / t) ≤
        2 * (Gamma3 + 1) - 0.88 * k1' - 0.22 * k1' ^ 2 * 2 := by
      have hk1_ub : 0.88 * k1' ≤ 0.7402 * (sr / t) := by
        rw [hk1'_sr]; nlinarith only [hs1_hi, div_nonneg hsr_pos.le ht0.le]
      rw [hsr_sq, hGam3_def]; linarith only [hg3_min, hk1_sq, hk1_ub]
    have hnum := num_II1_1m hsr_ge ht0 hsh_lo hsh_hi hd2_tsr hd2_hi hE_t
    dsimp only at hnum
    rw [← hX_tsr] at hnum
    apply ge_D_of_psi_gt_one_univ (by omega) _ hnum
    have hz2_eq : z2 = k2 * eps2 := by rw [hz2_def, hk2_def]
    have hz1_sq : z1 ^ 2 ≤ (k1' * b) ^ 2 := by nlinarith only [hz1_nn, hz1_le]
    have hma := min_le_min_left (0 : ℝ) hca_ge
    have hmb : min 0 (2 * (1.12 * sr ^ 2 - 6 + 2 * (-min (2.589 * X) (2.819 * sr)) - 2.332 * X -
          0.7402 * (sr / t))) ≤
        min 0 (2 * (2 * (Gamma3 + 1) - 0.88 * k1' - 0.22 * k1' ^ 2 * 2)) :=
      min_le_min_left 0 (by linarith only [hcb_ge])
    have hqa' : eps2 * (2 * Gamma2 + 3.56 - 3.12 * k2 - 0.78 * k2 ^ 2 * eps2) =
        2 * (Gamma2 + 1) * eps2 + 1.56 * eps2 - 0.78 * z2 ^ 2 - 3.12 * z2 := by rw [hz2_eq]; ring
    have hqb' : b * (2 * (Gamma3 + 1) - 0.88 * k1' - 0.22 * k1' ^ 2 * b) =
        2 * (Gamma3 + 1) * b - 0.22 * (k1' * b) ^ 2 - 0.88 * (k1' * b) := by ring
    linarith only [hcomb, hQ_m, hE1, hbase_g, hGamma_lin, hsq_nn, heps1_lo,
      hz1_le, hz1_sq, hqa, hqb, hqa', hqb', hma, hmb]
  · -- Pair 3, φ < 0 (w = 0.73)
    have hz3_le : z3 ≤ k3' * b := by
      rw [hz3_def, hk3'_def, hb_def]
      have hdiv : eps3 / u ≤ (eps1 + eps3) / d2 := by
        rw [div_le_div_iff₀ hu hd2_pos, hd2_def]
        have hm := (div_le_div_iff₀ hu hw).1 h31
        linarith only [hm]
      have hmul := mul_le_mul_of_nonneg_left hdiv hs3_pos.le
      have hL : s3 u w * (eps3 / u) = s3 u w / u * eps3 := by ring
      have hR : s3 u w * ((eps1 + eps3) / d2) = s3 u w / d2 * (eps1 + eps3) := by ring
      linarith only [hmul, hL, hR]
    have hz3_nn : 0 ≤ z3 := by rw [hz3_def]; exact mul_nonneg (div_nonneg hs3_pos.le hu.le) heps3_lo
    have hcomb : 0.73 * (Q + 2 * g2 - 4 +
          (2 * ((Gamma1 + 1) * eps1 + (Gamma2 + 1) * eps2 + (Gamma3 + 1) * eps3) +
            (eps1 ^ 2 + eps2 ^ 2 + eps3 ^ 2)) + 2 * eps2 - z2 ^ 2 - 4 * z2) +
        0.27 * (Q + 2 * g3 - 4 +
          (2 * ((Gamma1 + 1) * eps1 + (Gamma2 + 1) * eps2 + (Gamma3 + 1) * eps3) +
            (eps1 ^ 2 + eps2 ^ 2 + eps3 ^ 2)) + 2 * eps3 - z3 ^ 2 - 4 * z3) - piMax n ≤
        4 * (((B1v + B2v + B3v : ℕ) : ℝ) - (Tstar n : ℝ)) := by
      linarith only [hS1_2, hS1_3]
    have hqa := concave_quad_min (eps := eps2) (e := 1)
      (A := 2 * Gamma2 + 3.46 - 2.92 * k2) (B := 0.73 * k2 ^ 2) heps2_lo heps2_hi.le (by positivity)
    have hqb := concave_quad_min (eps := b) (e := 2)
      (A := 2 * (Gamma3 + 1) - 1.08 * k3') (B := 0.27 * k3' ^ 2) hb0 hb2 (by positivity)
    have hg2_base : -2.520 * X ≤ 1.46 * g2 := by
      have hpx : -(1 / 3) * X ≤ phi * X := by nlinarith only [hphi_lo, hX_pos]
      linarith only [hg2_phi_lb, hpx, hX_pos]
    have hca_ge : 0.54 * sr ^ 2 - 4.54 - 2.430 * X - 1.947 * (sr / t) ≤
        1 * (2 * Gamma2 + 3.46 - 2.92 * k2 - 0.73 * k2 ^ 2 * 1) := by
      have hk2_ub : 2.92 * k2 ≤ 1.947 * (sr / t) := by
        rw [hk2_sr]; nlinarith only [hs2_le23, div_nonneg hsr_pos.le ht0.le]
      have hphi_term : -2.430 * X ≤ 2 * g2 - 0.73 * (4.2 * phi * X) := by
        have hpx : -(1 / 3) * X ≤ phi * X := by nlinarith only [hphi_lo, hX_pos]
        have hrw : 4.2 * phi * X = 4.2 * (phi * X) := by ring
        linarith only [hg2_phi_lb, hpx, hrw, hX_pos]
      rw [hsr_sq, hGam2_def]; linarith only [hphi_term, hk2_sq, hk2_ub]
    have hcb_ge : 0.92 * sr ^ 2 - 6 + 2 * (-min (2.589 * X) (2.819 * sr)) - 0.720 * (sr / t) ≤
        2 * (Gamma3 + 1) - 1.08 * k3' - 0.27 * k3' ^ 2 * 2 := by
      have hs3_le23 : s3 u w ≤ 2 / 3 := by rw [hs3_phi]; nlinarith only [hphi_lo, hd2_pos]
      have hk3_ub : 1.08 * k3' ≤ 0.720 * (sr / t) := by
        rw [hk3'_sr]; nlinarith only [hs3_le23, div_nonneg hsr_pos.le ht0.le]
      rw [hsr_sq, hGam3_def]; linarith only [hg3_min, hk3_sq, hk3_ub]
    have hnum := num_II1_3m hsr_ge ht0 hsh_lo hsh_hi hd2_tsr hd2_hi hE_t
    dsimp only at hnum
    rw [← hX_tsr] at hnum
    apply ge_D_of_psi_gt_one_univ (by omega) _ hnum
    have hz2_eq : z2 = k2 * eps2 := by rw [hz2_def, hk2_def]
    have hz3_sq : z3 ^ 2 ≤ (k3' * b) ^ 2 := by nlinarith only [hz3_nn, hz3_le]
    have hma := min_le_min_left (0 : ℝ) hca_ge
    have hmb : min 0 (2 * (0.92 * sr ^ 2 - 6 + 2 * (-min (2.589 * X) (2.819 * sr)) -
          0.720 * (sr / t))) ≤
        min 0 (2 * (2 * (Gamma3 + 1) - 1.08 * k3' - 0.27 * k3' ^ 2 * 2)) :=
      min_le_min_left 0 (by linarith only [hcb_ge])
    have hqa' : eps2 * (2 * Gamma2 + 3.46 - 2.92 * k2 - 0.73 * k2 ^ 2 * eps2) =
        2 * (Gamma2 + 1) * eps2 + 1.46 * eps2 - 0.73 * z2 ^ 2 - 2.92 * z2 := by rw [hz2_eq]; ring
    have hqb' : b * (2 * (Gamma3 + 1) - 1.08 * k3' - 0.27 * k3' ^ 2 * b) =
        2 * (Gamma3 + 1) * b - 0.27 * (k3' * b) ^ 2 - 1.08 * (k3' * b) := by ring
    linarith only [hcomb, hQ_m, hE1, hg2_base, hg3_min, hGamma_lin, hsq_nn, heps3_lo,
      hz3_le, hz3_sq, hqa, hqb, hqa', hqb', hma, hmb]

lemma caseII1_ge_33 {n B1v B2v B3v : ℕ} (hn : 33 ≤ n)
    {u w d2 X phi sh sr t g1 g2 g3 Gamma1 Gamma2 Gamma3 : ℝ}
    {eps1 eps2 eps3 z1 z2 z3 E Q : ℝ}
    (hu : 0 < u) (hw : 0 < w) (hcone : u + 2 * w ≤ 3 * rad n) (hr_lt : rad n < 0.0872)
    (h3nr : 3 * (n : ℝ) * rad n < 1.633 * sr)
    (hsr_ge : 5.7445 ≤ sr) (hsr_sq : sr ^ 2 = (n : ℝ)) (ht_def : t = X / sr)
    (hd2_def : d2 = u + w) (hd2_pos : 0 < d2) (hX_def : X = (n : ℝ) * d2)
    (hphi_lo : -1 / 3 ≤ phi) (hphi_hi : phi ≤ 1 / 3) (hsh_def : sh = 1 + 3 * phi ^ 2)
    (hs1_phi : s1 u w = 2 / 3 + (1 - phi) * d2 / 2)
    (hs2_phi : s2 u w = 2 / 3 + phi * d2)
    (hs3_phi : s3 u w = 2 / 3 - (1 + phi) * d2 / 2)
    (hs1_hi : s1 u w ≤ 0.8411) (hs2_hi : s2 u w ≤ 0.7103) (hs3_lo : 0.5794 ≤ s3 u w)
    (hs3_lt_s2 : s3 u w < s2 u w) (hs2_lt_s1 : s2 u w < s1 u w)
    (hg1_phi : g1 = 3 * (1 - phi) * X / (2 * s1 u w))
    (hg2_phi : g2 = 3 * phi * X / s2 u w)
    (hg3_phi : g3 = -3 * (1 + phi) * X / (2 * s3 u w))
    (hg3_cone : g3 = -(n : ℝ) * (u + 2 * w) / s3 u w)
    (hGam1_def : Gamma1 = ((n : ℝ) - 4) + g1)
    (hGam2_def : Gamma2 = ((n : ℝ) - 4) + g2)
    (hGam3_def : Gamma3 = ((n : ℝ) - 4) + g3)
    (heps1_lo : 0 ≤ eps1) (heps1_hi : eps1 < 1)
    (heps2_lo : 0 ≤ eps2) (heps2_hi : eps2 < 1)
    (heps3_lo : 0 ≤ eps3) (heps3_hi : eps3 < 1)
    (hz1_def : z1 = s1 u w / w * eps1) (hz2_def : z2 = s2 u w / d2 * eps2)
    (hz3_def : z3 = s3 u w / u * eps3)
    (hE1 : 1 ≤ E)
    (hE_exact : E ≤ (9 / (4 * s3 u w)) * sh * X ^ 2 / (n : ℝ))
    (hQE_pos : 0 ≤ phi →
      3.375 * sh * X ^ 2 + 6 * E ≤ Q ∧
      E ≤ (27 / 8 + 27 / 16 * d2 + 2.915 * d2 ^ 2) * sh * X ^ 2 / (n : ℝ))
    (hQE_neg : phi < 0 →
      (3.375 - 6.75 * d2 + 7.71 * d2 ^ 2) * sh * X ^ 2 + 6 * E ≤ Q ∧
      E ≤ (27 / 8 + 2.915 * d2 ^ 2) * sh * X ^ 2 / (n : ℝ))
    (hS1_1 : Q + 2 * g1 - 4 +
        (2 * ((Gamma1 + 1) * eps1 + (Gamma2 + 1) * eps2 + (Gamma3 + 1) * eps3) +
          (eps1 ^ 2 + eps2 ^ 2 + eps3 ^ 2)) + 2 * eps1 - z1 ^ 2 - 4 * z1 - piMax n ≤
        4 * (((B1v + B2v + B3v : ℕ) : ℝ) - (Tstar n : ℝ)))
    (hS1_2 : Q + 2 * g2 - 4 +
        (2 * ((Gamma1 + 1) * eps1 + (Gamma2 + 1) * eps2 + (Gamma3 + 1) * eps3) +
          (eps1 ^ 2 + eps2 ^ 2 + eps3 ^ 2)) + 2 * eps2 - z2 ^ 2 - 4 * z2 - piMax n ≤
        4 * (((B1v + B2v + B3v : ℕ) : ℝ) - (Tstar n : ℝ)))
    (hS1_3 : Q + 2 * g3 - 4 +
        (2 * ((Gamma1 + 1) * eps1 + (Gamma2 + 1) * eps2 + (Gamma3 + 1) * eps3) +
          (eps1 ^ 2 + eps2 ^ 2 + eps3 ^ 2)) + 2 * eps3 - z3 ^ 2 - 4 * z3 - piMax n ≤
        4 * (((B1v + B2v + B3v : ℕ) : ℝ) - (Tstar n : ℝ))) :
    D n ≤ B1v + B2v + B3v := by
  have hsr_pos : 0 < sr := by linarith only [hsr_ge]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by rw [← hsr_sq]; positivity
  have hX_pos : 0 < X := by rw [hX_def]; exact mul_pos hn_pos hd2_pos
  have ht0 : 0 < t := by rw [ht_def]; exact div_pos hX_pos hsr_pos
  have hX_tsr : X = t * sr := by rw [ht_def, div_mul_cancel₀ _ (ne_of_gt hsr_pos)]
  have hd2_tsr : d2 = t / sr := by
    rw [ht_def, hX_def, ← hsr_sq]; field_simp [ne_of_gt hsr_pos]
  have hd2_hi : d2 ≤ 0.2616 := by linarith only [hd2_def, hw, hcone, hr_lt]
  have hs3_pos : 0 < s3 u w := by linarith only [hs3_lo]
  have hs2_pos : 0 < s2 u w := lt_trans hs3_pos hs3_lt_s2
  have hs1_pos : 0 < s1 u w := lt_trans hs2_pos hs2_lt_s1
  have hsh_lo : 1 ≤ sh := by rw [hsh_def]; nlinarith only [sq_nonneg phi]
  have hsh_hi : sh ≤ 4 / 3 := by rw [hsh_def]; nlinarith only [hphi_lo, hphi_hi]
  have hg3_lt_g1 : g3 ≤ g1 := by
    have h1 : g3 < 0 := by rw [hg3_cone]; exact div_neg_of_neg_of_pos (by nlinarith only [hn_pos, hu, hw]) hs3_pos
    have h2 : 0 < g1 := by rw [hg1_phi]; exact div_pos (by nlinarith only [hphi_hi, hX_pos]) (by positivity)
    linarith only [h1, h2]
  have hg3_cap : -2.819 * sr ≤ g3 := by
    rw [hg3_cone, le_div_iff₀ hs3_pos]
    have h1 : (n : ℝ) * (u + 2 * w) ≤ 3 * (n : ℝ) * rad n := by nlinarith only [hcone, hn_pos]
    nlinarith only [h1, h3nr, hs3_lo, hsr_pos]
  let b : ℝ := eps1 + eps3
  have hb0 : 0 ≤ b := by dsimp [b]; linarith only [heps1_lo, heps3_lo]
  have hb2 : b ≤ 2 := by dsimp [b]; linarith only [heps1_hi, heps3_hi]
  let k1' : ℝ := s1 u w / d2
  let k2 : ℝ := s2 u w / d2
  let k3' : ℝ := s3 u w / d2
  have hk1'_sr : k1' = s1 u w * (sr / t) := by
    dsimp [k1']; rw [hd2_tsr]; field_simp [ne_of_gt ht0, ne_of_gt hsr_pos]
  have hk2_sr : k2 = s2 u w * (sr / t) := by
    dsimp [k2]; rw [hd2_tsr]; field_simp [ne_of_gt ht0, ne_of_gt hsr_pos]
  have hk3'_sr : k3' = s3 u w * (sr / t) := by
    dsimp [k3']; rw [hd2_tsr]; field_simp [ne_of_gt ht0, ne_of_gt hsr_pos]
  have hk3_sq_E : k3' ^ 2 * E ≤ 2 * (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hE_exact (sq_nonneg k3')
    have h2 : k3' ^ 2 * ((9 / (4 * s3 u w)) * sh * X ^ 2 / (n : ℝ)) =
        (9 / 4) * s3 u w * sh * (n : ℝ) := by
      dsimp [k3']; rw [hX_def]; field_simp [ne_of_gt hd2_pos, ne_of_gt hs3_pos, ne_of_gt hn_pos]
    have hs3_le23 : s3 u w ≤ 2 / 3 := by rw [hs3_phi]; nlinarith only [hphi_lo, hd2_pos]
    have h3 : (9 / 4) * s3 u w * sh ≤ 2 := by nlinarith only [hs3_pos, hs3_le23, hsh_lo, hsh_hi]
    nlinarith only [h1, h2, h3, hn_pos]
  have hk3_sq : k3' ^ 2 ≤ 2 * (n : ℝ) := by nlinarith only [hk3_sq_E, hE1, sq_nonneg k3']
  have hGamma_lin : 2 * (Gamma3 + 1) * b ≤
      2 * ((Gamma1 + 1) * eps1 + (Gamma3 + 1) * eps3) := by
    dsimp [b]; rw [hGam1_def, hGam3_def]; nlinarith only [hg3_lt_g1, heps1_lo]
  have hsq_nn : 0 ≤ eps1 ^ 2 + eps2 ^ 2 + eps3 ^ 2 := by positivity
  by_cases hphi0 : 0 ≤ phi
  · obtain ⟨hQ_p, hE_p⟩ := hQE_pos hphi0
    exact caseII1_pos_ge_33 hn hu hw hcone hr_lt hsr_ge hsr_sq hsr_pos hn_pos hX_pos ht0 hX_tsr
      hd2_def hd2_pos hX_def hphi0 hphi_hi hsh_def hsh_lo hsh_hi hs1_phi hs2_phi hs3_phi
      hs2_hi hs3_lo hs1_pos hs2_pos hs3_pos hs2_lt_s1 hg1_phi hg2_phi hg3_phi hg3_cap
      hGam2_def hGam3_def heps1_lo heps2_lo heps2_hi heps3_lo rfl hb0 hb2 rfl rfl rfl
      hk1'_sr hk2_sr hk3'_sr hk3_sq hGamma_lin hsq_nn hz1_def hz2_def hz3_def
      hE1 hQ_p hE_p hS1_1 hS1_2 hS1_3
  · push Not at hphi0
    obtain ⟨hQ_m, hE_m⟩ := hQE_neg hphi0
    exact caseII1_neg_ge_33 hn hu hw hsr_ge hsr_sq hsr_pos hn_pos hX_pos ht0 hX_tsr
      hd2_def hd2_pos hd2_tsr hd2_hi hX_def hphi_lo hphi0 hsh_def hsh_lo hsh_hi
      hs1_phi hs2_phi hs3_phi hs1_hi hs3_lo hs1_pos hs2_pos hs3_pos hs3_lt_s2
      hg1_phi hg2_phi hg3_phi hg3_cap hGam2_def hGam3_def heps1_lo heps2_lo heps2_hi heps3_lo
      rfl hb0 hb2 rfl rfl rfl hk1'_sr hk2_sr hk3'_sr hk3_sq hGamma_lin hsq_nn
      hz1_def hz2_def hz3_def hE1 hQ_m hE_m hS1_1 hS1_2 hS1_3

end

end CheeseCutM
