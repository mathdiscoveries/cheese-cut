/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CheeseCutM.MaxLeanCaseI
public import CheeseCutM.MaxLeanII2

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Case II-2 (`N ≤ 0`, `E < 1`) for Unconditional Theorem A (`n ≥ 33`)

Two-step `d₂ < 0.100` bootstrap and exact `(S2)` cancellation closing Case II-2
uniformly for all `n ≥ 33`.
-/

@[expose] public section

namespace CheeseCutM

noncomputable section

/-! ### Case II-2 (`N ≤ 0`, `E < 1`) for all `n ≥ 33` -/

lemma caseII2_ge_33 {n B1v B2v B3v : ℕ} (hn : 33 ≤ n)
    {u w d2 X phi sh sr t g1 g2 g3 Gamma1 Gamma2 Gamma3 : ℝ}
    {j1 j2 j3 : ℤ} {eps1 eps2 eps3 z1 z2 z3 E Q : ℝ}
    (hu : 0 < u) (hw : 0 < w)
    (hsr_ge : 5.7445 ≤ sr) (hsr_sq : sr ^ 2 = (n : ℝ)) (ht_def : t = X / sr)
    (hd2_def : d2 = u + w) (hd2_pos : 0 < d2) (hX_def : X = (n : ℝ) * d2)
    (hphi_lo : -1 / 3 ≤ phi) (hphi_hi : phi ≤ 1 / 3) (hsh_def : sh = 1 + 3 * phi ^ 2)
    (hs1_phi : s1 u w = 2 / 3 + (1 - phi) * d2 / 2)
    (hs2_phi : s2 u w = 2 / 3 + phi * d2)
    (hs3_phi : s3 u w = 2 / 3 - (1 + phi) * d2 / 2)
    (hs1_hi : s1 u w ≤ 0.8411) (hs3_lo : 0.5794 ≤ s3 u w)
    (hs3_lt_s2 : s3 u w < s2 u w) (hs2_lt_s1 : s2 u w < s1 u w)
    (hg1_phi : g1 = 3 * (1 - phi) * X / (2 * s1 u w))
    (hg3_phi : g3 = -3 * (1 + phi) * X / (2 * s3 u w))
    (hg3_lt_g2 : g3 < g2) (hg3_lt_g1 : g3 < g1)
    (hGam1_def : Gamma1 = ((n : ℝ) - 4) + g1)
    (hGam2_def : Gamma2 = ((n : ℝ) - 4) + g2)
    (hGam3_def : Gamma3 = ((n : ℝ) - 4) + g3)
    (hJ1_ge : 1 ≤ (n : ℤ) - 4 + j1) (hJ2_ge : 1 ≤ (n : ℤ) - 4 + j2)
    (hJ3_ge : 1 ≤ (n : ℤ) - 4 + j3)
    (hB1_T : T2 ((n : ℤ) - 4 + j1) ≤ B1v) (hB3_T : T2 ((n : ℤ) - 4 + j3) ≤ B3v)
    (hB1_Q : (T2 ((n : ℤ) - 4 + j1 + 1) : ℝ) - (z1 + 2) ^ 2 / 4 ≤ (B1v : ℝ))
    (hB2_Q : (T2 ((n : ℤ) - 4 + j2 + 1) : ℝ) - (z2 + 2) ^ 2 / 4 ≤ (B2v : ℝ))
    (hB3_Q : (T2 ((n : ℤ) - 4 + j3 + 1) : ℝ) - (z3 + 2) ^ 2 / 4 ≤ (B3v : ℝ))
    (hj1 : (j1 : ℝ) = g1 + eps1) (hj2 : (j2 : ℝ) = g2 + eps2) (hj3 : (j3 : ℝ) = g3 + eps3)
    (heps1_lo : 0 ≤ eps1) (heps2_lo : 0 ≤ eps2) (heps3_lo : 0 ≤ eps3)
    (hz1_def : z1 = s1 u w / w * eps1) (hz2_def : z2 = s2 u w / d2 * eps2)
    (hz3_def : z3 = s3 u w / u * eps3)
    (hN_le : j1 + j2 + j3 < 1)
    (hE_def : E = -(g1 + g2 + g3)) (hE_pos : 0 < E) (hE1 : E < 1)
    (hN_eq : ((j1 + j2 + j3 : ℤ) : ℝ) = eps1 + eps2 + eps3 - E)
    (hA3 : 2 * ((n : ℝ) - 3) * ((j1 + j2 + j3 : ℤ) : ℝ) +
        ((j1 : ℝ) ^ 2 + (j2 : ℝ) ^ 2 + (j3 : ℝ) ^ 2) =
      Q + 2 * ((Gamma1 + 1) * eps1 + (Gamma2 + 1) * eps2 + (Gamma3 + 1) * eps3) +
        (eps1 ^ 2 + eps2 ^ 2 + eps3 ^ 2))
    (hE_lb_exact : (9 / (4 * s1 u w)) * sh * X ^ 2 / (n : ℝ) ≤ E)
    (hE_ub_exact : E ≤ (9 / (4 * s3 u w)) * sh * X ^ 2 / (n : ℝ))
    (hQE_pos : 0 ≤ phi →
      3.375 * sh * X ^ 2 + 6 * E ≤ Q ∧
      E ≤ (27 / 8 + 27 / 16 * d2 + 2.915 * d2 ^ 2) * sh * X ^ 2 / (n : ℝ))
    (hQE_neg : phi < 0 →
      (3.375 - 6.75 * d2 + 7.71 * d2 ^ 2) * sh * X ^ 2 + 6 * E ≤ Q ∧
      E ≤ (27 / 8 + 2.915 * d2 ^ 2) * sh * X ^ 2 / (n : ℝ)) :
    D n ≤ B1v + B2v + B3v := by
  have hn_r : (33 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsr_pos : 0 < sr := by linarith only [hsr_ge]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn_r]
  have hX_pos : 0 < X := by rw [hX_def]; exact mul_pos hn_pos hd2_pos
  have ht0 : 0 < t := by rw [ht_def]; exact div_pos hX_pos hsr_pos
  have hX_tsr : X = t * sr := by rw [ht_def, div_mul_cancel₀ _ (ne_of_gt hsr_pos)]
  have hd2_tsr : d2 = t / sr := by
    rw [ht_def, hX_def, ← hsr_sq]; field_simp [ne_of_gt hsr_pos]
  have hs3_pos : 0 < s3 u w := by linarith only [hs3_lo]
  have hs2_pos : 0 < s2 u w := lt_trans hs3_pos hs3_lt_s2
  have hs1_pos : 0 < s1 u w := lt_trans hs2_pos hs2_lt_s1
  have hsh_lo : 1 ≤ sh := by rw [hsh_def]; nlinarith only [sq_nonneg phi]
  have hsh_hi : sh ≤ 4 / 3 := by rw [hsh_def]; nlinarith only [hphi_lo, hphi_hi]
  -- N = 0 and eps1 + eps2 + eps3 = E
  have hN_eq0 : j1 + j2 + j3 = 0 := by
    have : (-1 : ℝ) < ((j1 + j2 + j3 : ℤ) : ℝ) := by
      linarith only [hN_eq, heps1_lo, heps2_lo, heps3_lo, hE1]
    have : (-1 : ℤ) < j1 + j2 + j3 := by exact_mod_cast this
    omega
  have heps_sum : eps1 + eps2 + eps3 = E := by
    have : ((j1 + j2 + j3 : ℤ) : ℝ) = 0 := by exact_mod_cast hN_eq0
    linarith only [hN_eq, this]
  -- Two-step bootstrap: d2 < 0.100
  have hE_sh_t : ∀ c : ℝ, c ≤ 9 / (4 * s1 u w) → c * sh * t ^ 2 ≤ E := by
    intro c hc
    have hshX2 : sh * X ^ 2 / (n : ℝ) = sh * t ^ 2 := by
      rw [hX_tsr, ← hsr_sq]; field_simp [ne_of_gt hsr_pos]
    have h1 := mul_le_mul_of_nonneg_right hc (mul_nonneg (by linarith only [hsh_lo]) (sq_nonneg t))
    have hrw : (9 / (4 * s1 u w)) * sh * X ^ 2 / (n : ℝ) = (9 / (4 * s1 u w)) * (sh * t ^ 2) := by
      rw [← hshX2]; ring
    have hrw2 : c * (sh * t ^ 2) = c * sh * t ^ 2 := by ring
    linarith only [hE_lb_exact, hrw, hrw2, h1]
  have hd2_step1 : d2 < 0.1065 := by
    have h1 : 2.675 * sh * t ^ 2 ≤ E := hE_sh_t 2.675 (by rw [le_div_iff₀ (by positivity)]; linarith only [hs1_hi])
    have ht2 : 2.675 * t ^ 2 < 1 := by nlinarith only [h1, hE1, hsh_lo, sq_nonneg t]
    have hd2_sq : d2 ^ 2 < 0.1065 ^ 2 := by
      rw [hd2_tsr, div_pow, hsr_sq, div_lt_iff₀ hn_pos]; nlinarith only [ht2, hn_r]
    nlinarith only [hd2_sq, hd2_pos]
  have hs1_step1 : s1 u w ≤ 0.7377 := by rw [hs1_phi]; nlinarith only [hphi_lo, hd2_pos, hd2_step1]
  have hd2_sharp : d2 < 0.100 := by
    have h1 : 3.050 * sh * t ^ 2 ≤ E := hE_sh_t 3.050 (by rw [le_div_iff₀ (by positivity)]; linarith only [hs1_step1])
    have ht2 : 3.050 * t ^ 2 < 1 := by nlinarith only [h1, hE1, hsh_lo, sq_nonneg t]
    have hd2_sq : d2 ^ 2 < 0.100 ^ 2 := by
      rw [hd2_tsr, div_pow, hsr_sq, div_lt_iff₀ hn_pos]; nlinarith only [ht2, hn_r]
    nlinarith only [hd2_sq, hd2_pos]
  -- Tight bounds on s1, s2, s3, E, Q from d2 < 0.100
  have hs1_sharp : s1 u w ≤ 0.7334 := by rw [hs1_phi]; nlinarith only [hphi_lo, hd2_pos, hd2_sharp]
  have hs2_sharp : s2 u w ≤ 0.7001 := by rw [hs2_phi]; nlinarith only [hphi_hi, hd2_pos, hd2_sharp]
  have hs3_sharp : 0.6 ≤ s3 u w := by rw [hs3_phi]; nlinarith only [hphi_hi, hd2_pos, hd2_sharp]
  have hE_lb_3067 : 3.067 * sh * t ^ 2 ≤ E :=
    hE_sh_t 3.067 (by rw [le_div_iff₀ (by positivity)]; linarith only [hs1_sharp])
  have hE_ub_3751 : E ≤ 3.751 * sh * t ^ 2 := by
    have hc : 9 / (4 * s3 u w) ≤ 3.751 := by rw [div_le_iff₀ (by positivity)]; linarith only [hs3_sharp]
    have hshX2 : sh * X ^ 2 / (n : ℝ) = sh * t ^ 2 := by
      rw [hX_tsr, ← hsr_sq]; field_simp [ne_of_gt hsr_pos]
    have h1 := mul_le_mul_of_nonneg_right hc (mul_nonneg (by linarith only [hsh_lo]) (sq_nonneg t))
    have hrw : (9 / (4 * s3 u w)) * sh * X ^ 2 / (n : ℝ) = (9 / (4 * s3 u w)) * (sh * t ^ 2) := by
      rw [← hshX2]; ring
    have hrw2 : 3.751 * (sh * t ^ 2) = 3.751 * sh * t ^ 2 := by ring
    linarith only [hE_ub_exact, hrw, hrw2, h1]
  have hQ_all : 2.777 * sh * t ^ 2 * sr ^ 2 + 6 * E ≤ Q := by
    have hshX2_eq : sh * X ^ 2 = sh * t ^ 2 * sr ^ 2 := by rw [hX_tsr]; ring
    by_cases hp : 0 ≤ phi
    · have h1 := (hQE_pos hp).1
      have hnn : 0 ≤ sh * t ^ 2 * sr ^ 2 :=
        mul_nonneg (mul_nonneg (by linarith only [hsh_lo]) (sq_nonneg t)) (sq_nonneg sr)
      have hrw1 : 3.375 * sh * X ^ 2 = 3.375 * (sh * t ^ 2 * sr ^ 2) := by rw [hX_tsr]; ring
      have hrw2 : 2.777 * (sh * t ^ 2 * sr ^ 2) = 2.777 * sh * t ^ 2 * sr ^ 2 := by ring
      linarith only [h1, hnn, hrw1, hrw2]
    · push Not at hp
      have h1 := (hQE_neg hp).1
      have hq : 2.777 ≤ 3.375 - 6.75 * d2 + 7.71 * d2 ^ 2 :=
        le_trans (by norm_num) (q_neg_mono hd2_sharp.le (by norm_num))
      have hnn : 0 ≤ sh * X ^ 2 := mul_nonneg (by linarith only [hsh_lo]) (sq_nonneg X)
      have h2 := mul_le_mul_of_nonneg_right hq hnn
      have hrw : (3.375 - 6.75 * d2 + 7.71 * d2 ^ 2) * sh * X ^ 2 =
          (3.375 - 6.75 * d2 + 7.71 * d2 ^ 2) * (sh * X ^ 2) := by ring
      have hrw2 : 2.777 * (sh * X ^ 2) = 2.777 * sh * t ^ 2 * sr ^ 2 := by rw [hshX2_eq]; ring
      linarith only [h1, h2, hrw, hrw2]
  let k1' : ℝ := s1 u w / d2
  let k2 : ℝ := s2 u w / d2
  have hk1'_sr : k1' = s1 u w * (sr / t) := by
    dsimp [k1']; rw [hd2_tsr]; field_simp [ne_of_gt ht0, ne_of_gt hsr_pos]
  have hk2_sr : k2 = s2 u w * (sr / t) := by
    dsimp [k2]; rw [hd2_tsr]; field_simp [ne_of_gt ht0, ne_of_gt hsr_pos]
  have hGam_E : 2 * (Gamma3 + 1) * E ≤
      2 * ((Gamma1 + 1) * eps1 + (Gamma2 + 1) * eps2 + (Gamma3 + 1) * eps3) := by
    rw [hGam1_def, hGam2_def, hGam3_def, ← heps_sum]
    nlinarith only [hg3_lt_g1, hg3_lt_g2, heps1_lo, heps2_lo]
  have hsq_nn : 0 ≤ eps1 ^ 2 + eps2 ^ 2 + eps3 ^ 2 := by positivity
  have hz1_nn : 0 ≤ z1 := by rw [hz1_def]; exact mul_nonneg (div_nonneg hs1_pos.le hw.le) heps1_lo
  have hz2_nn : 0 ≤ z2 := by rw [hz2_def]; exact mul_nonneg (div_nonneg hs2_pos.le hd2_pos.le) heps2_lo
  have hz3_nn : 0 ≤ z3 := by rw [hz3_def]; exact mul_nonneg (div_nonneg hs3_pos.le hu.le) heps3_lo
  set J1 : ℤ := (n : ℤ) - 4 + j1
  set J2 : ℤ := (n : ℤ) - 4 + j2
  set J3 : ℤ := (n : ℤ) - 4 + j3
  rcases le_total (eps1 / w) (eps3 / u) with h13 | h31
  · -- Branch S2_12: shift (j1 + 1, j2 + 1, j3)
    have hA0 := identity_A0 n (by omega) (j1 + 1) (j2 + 1) j3 (by omega) (by omega) (by omega)
    dsimp only at hA0
    have e1 : (n : ℤ) - 1 - 3 + (j1 + 1) = J1 + 1 := by dsimp [J1]; omega
    have e2 : (n : ℤ) - 1 - 3 + (j2 + 1) = J2 + 1 := by dsimp [J2]; omega
    have e3 : (n : ℤ) - 1 - 3 + j3 = J3 := by dsimp [J3]; omega
    rw [e1, e2, e3] at hA0
    have hA0r := congrArg (Int.cast (R := ℝ)) hA0
    have hpi := pi_le_piMax n (J1 + 1) (J2 + 1) J3
    have hB3_Tr : (T2 J3 : ℝ) ≤ (B3v : ℝ) := by exact_mod_cast hB3_T
    have hz12_le : z1 + z2 ≤ k1' * E := by
      have hdiv : eps1 / w ≤ (eps1 + eps3) / d2 := by
        rw [div_le_div_iff₀ hw hd2_pos, hd2_def]
        have hm := (div_le_div_iff₀ hw hu).1 h13
        linarith only [hm]
      have hz1s : z1 / s1 u w = eps1 / w := by rw [hz1_def]; field_simp [ne_of_gt hs1_pos, ne_of_gt hw]
      have hz2s : z2 / s2 u w = eps2 / d2 := by rw [hz2_def]; field_simp [ne_of_gt hs2_pos, ne_of_gt hd2_pos]
      have hsum : z1 / s1 u w + z2 / s2 u w ≤ E / d2 := by
        rw [hz1s, hz2s]
        have heq : (eps1 + eps3) / d2 + eps2 / d2 = E / d2 := by rw [← add_div, ← heps_sum]; ring
        linarith only [hdiv, heq]
      have ha : z1 = s1 u w * (z1 / s1 u w) := (mul_div_cancel₀ _ (ne_of_gt hs1_pos)).symm
      have hb : z2 ≤ s1 u w * (z2 / s2 u w) := by
        rw [mul_div_assoc', le_div_iff₀ hs2_pos]; nlinarith only [hs2_lt_s1, hz2_nn]
      have hmul := mul_le_mul_of_nonneg_left hsum hs1_pos.le
      have hrw : s1 u w * (E / d2) = k1' * E := by dsimp [k1']; ring
      linarith only [ha, hb, hmul, hrw]
    have hk1_sq_E : k1' ^ 2 * E ≤ 2 * (n : ℝ) + 5.3 * X := by
      by_cases hp : 0 ≤ phi
      · have h1 := mul_le_mul_of_nonneg_left (hQE_pos hp).2 (sq_nonneg k1')
        have h2 : k1' ^ 2 * ((27 / 8 + 27 / 16 * d2 + 2.915 * d2 ^ 2) * sh * X ^ 2 / (n : ℝ)) =
            (n : ℝ) * ((2 / 3 + (1 - phi) * d2 / 2) ^ 2 * (1 + 3 * phi ^ 2) *
              (27 / 8 + 27 / 16 * d2 + 2.915 * d2 ^ 2)) := by
          dsimp [k1']; rw [hs1_phi, hsh_def, hX_def]; field_simp [ne_of_gt hd2_pos, ne_of_gt hn_pos]
        have hp' := mul_le_mul_of_nonneg_left (poly_k1E_pos hp hphi_hi hd2_pos.le (by linarith only [hd2_sharp])) hn_pos.le
        have h4 : (n : ℝ) * (2 + 4 * d2) = 2 * (n : ℝ) + 4 * X := by rw [hX_def]; ring
        linarith only [h1, h2, hp', h4, hX_pos]
      · push Not at hp
        have h1 := mul_le_mul_of_nonneg_left (hQE_neg hp).2 (sq_nonneg k1')
        have h2 : k1' ^ 2 * ((27 / 8 + 2.915 * d2 ^ 2) * sh * X ^ 2 / (n : ℝ)) =
            (n : ℝ) * ((2 / 3 + (1 - phi) * d2 / 2) ^ 2 * (1 + 3 * phi ^ 2) *
              (27 / 8 + 2.915 * d2 ^ 2)) := by
          dsimp [k1']; rw [hs1_phi, hsh_def, hX_def]; field_simp [ne_of_gt hd2_pos, ne_of_gt hn_pos]
        have hp' := mul_le_mul_of_nonneg_left (poly_k1E_neg hphi_lo hp.le hd2_pos.le (by linarith only [hd2_sharp])) hn_pos.le
        have h4 : (n : ℝ) * (2 + 5.3 * d2) = 2 * (n : ℝ) + 5.3 * X := by rw [hX_def]; ring
        linarith only [h1, h2, hp', h4]
    have hz12_sq : z1 ^ 2 + z2 ^ 2 ≤ 2 * (n : ℝ) * E + 5.3 * X * E := by
      have h1 : z1 ^ 2 + z2 ^ 2 ≤ (z1 + z2) ^ 2 := by nlinarith only [hz1_nn, hz2_nn]
      have h2 : (z1 + z2) ^ 2 ≤ (k1' * E) ^ 2 := by nlinarith only [hz1_nn, hz2_nn, hz12_le]
      have h3 : (k1' * E) ^ 2 = (k1' ^ 2 * E) * E := by ring
      have h4 := mul_le_mul_of_nonneg_right hk1_sq_E hE_pos.le
      have h5 : (2 * (n : ℝ) + 5.3 * X) * E = 2 * (n : ℝ) * E + 5.3 * X * E := by ring
      linarith only [h1, h2, h3, h4, h5]
    have h4z12 : 4 * (z1 + z2) ≤ 4 * 0.7334 * (sr / t) * E := by
      have h1 : k1' ≤ 0.7334 * (sr / t) := by
        rw [hk1'_sr]; nlinarith only [hs1_sharp, div_nonneg hsr_pos.le ht0.le]
      have h2 := mul_le_mul_of_nonneg_right h1 hE_pos.le
      linarith only [hz12_le, h2]
    have hg3_pos_gain : 0 ≤ 2 * g3 * E - 2 * g3 := by
      have hg3_neg : g3 ≤ 0 := by rw [hg3_phi]; exact div_nonpos_of_nonpos_of_nonneg (by nlinarith only [hphi_lo, hX_pos]) (by positivity)
      nlinarith only [hg3_neg, hE1]
    have hnum := num_II2_S12 hsr_ge ht0 hsh_lo hsh_hi hE_pos hE1 hE_lb_3067 hE_ub_3751
    apply ge_D_of_psi_gt_one_univ (by omega) _ hnum
    push_cast at hA0r hA3 hpi ⊢
    have hring : 2 * ((n : ℝ) - 1 - 2) * ((j1 : ℝ) + 1 + ((j2 : ℝ) + 1) + (j3 : ℝ) - 1) +
        (((j1 : ℝ) + 1) ^ 2 + ((j2 : ℝ) + 1) ^ 2 + (j3 : ℝ) ^ 2) - 1 =
        2 * ((n : ℝ) - 3) +
        (2 * ((n : ℝ) - 3) * ((j1 : ℝ) + (j2 : ℝ) + (j3 : ℝ)) +
          ((j1 : ℝ) ^ 2 + (j2 : ℝ) ^ 2 + (j3 : ℝ) ^ 2)) + 2 * (j1 : ℝ) + 2 * (j2 : ℝ) + 1 := by ring
    have hz1r : (z1 + 2) ^ 2 = z1 ^ 2 + 4 * z1 + 4 := by ring
    have hz2r : (z2 + 2) ^ 2 = z2 ^ 2 + 4 * z2 + 4 := by ring
    have hGam_exp : 2 * (n : ℝ) * E - 6 * E + 2 * g3 * E ≤
        2 * ((Gamma1 + 1) * eps1 + (Gamma2 + 1) * eps2 + (Gamma3 + 1) * eps3) := by
      have hrw : 2 * (Gamma3 + 1) * E = 2 * (n : ℝ) * E - 6 * E + 2 * g3 * E := by
        rw [hGam3_def]; ring
      linarith only [hGam_E, hrw]
    have h2g12 : 2 * g1 + 2 * g2 = -2 * E - 2 * g3 := by linarith only [hE_def]
    have hgoal_rw : (-2 - 5.3 * t * sr) * E = -2 * E - 5.3 * X * E := by rw [hX_tsr]; ring
    have hsr_rw : 2 * (sr ^ 2 - 3) = 2 * ((n : ℝ) - 3) := by rw [hsr_sq]
    linarith only [hA0r, hA3, hring, hz1r, hz2r, hpi, hB1_Q, hB2_Q, hB3_Tr, hQ_all,
      hGam_exp, hsq_nn, hj1, hj2, heps1_lo, heps2_lo, h2g12, hg3_pos_gain, hz12_sq,
      h4z12, hgoal_rw, hsr_rw]
  · -- Branch S2_23: shift (j1, j2 + 1, j3 + 1)
    have hA0 := identity_A0 n (by omega) j1 (j2 + 1) (j3 + 1) (by omega) (by omega) (by omega)
    dsimp only at hA0
    have e1 : (n : ℤ) - 1 - 3 + j1 = J1 := by dsimp [J1]; omega
    have e2 : (n : ℤ) - 1 - 3 + (j2 + 1) = J2 + 1 := by dsimp [J2]; omega
    have e3 : (n : ℤ) - 1 - 3 + (j3 + 1) = J3 + 1 := by dsimp [J3]; omega
    rw [e1, e2, e3] at hA0
    have hA0r := congrArg (Int.cast (R := ℝ)) hA0
    have hpi := pi_le_piMax n J1 (J2 + 1) (J3 + 1)
    have hB1_Tr : (T2 J1 : ℝ) ≤ (B1v : ℝ) := by exact_mod_cast hB1_T
    have hz23_le : z2 + z3 ≤ k2 * E := by
      have hdiv : eps3 / u ≤ (eps1 + eps3) / d2 := by
        rw [div_le_div_iff₀ hu hd2_pos, hd2_def]
        have hm := (div_le_div_iff₀ hu hw).1 h31
        linarith only [hm]
      have hz2s : z2 / s2 u w = eps2 / d2 := by rw [hz2_def]; field_simp [ne_of_gt hs2_pos, ne_of_gt hd2_pos]
      have hz3s : z3 / s3 u w = eps3 / u := by rw [hz3_def]; field_simp [ne_of_gt hs3_pos, ne_of_gt hu]
      have hsum : z2 / s2 u w + z3 / s3 u w ≤ E / d2 := by
        rw [hz2s, hz3s]
        have heq : eps2 / d2 + (eps1 + eps3) / d2 = E / d2 := by rw [← add_div, ← heps_sum]; ring
        linarith only [hdiv, heq]
      have ha : z2 = s2 u w * (z2 / s2 u w) := (mul_div_cancel₀ _ (ne_of_gt hs2_pos)).symm
      have hb : z3 ≤ s2 u w * (z3 / s3 u w) := by
        rw [mul_div_assoc', le_div_iff₀ hs3_pos]; nlinarith only [hs3_lt_s2, hz3_nn]
      have hmul := mul_le_mul_of_nonneg_left hsum hs2_pos.le
      have hrw : s2 u w * (E / d2) = k2 * E := by dsimp [k2]; ring
      linarith only [ha, hb, hmul, hrw]
    have h2g23 : 2 * g2 + 2 * g3 = -2 * E - 2 * g1 := by linarith only [hE_def]
    have hGam_exp : 2 * (n : ℝ) * E - 6 * E + 2 * g3 * E ≤
        2 * ((Gamma1 + 1) * eps1 + (Gamma2 + 1) * eps2 + (Gamma3 + 1) * eps3) := by
      have hrw : 2 * (Gamma3 + 1) * E = 2 * (n : ℝ) * E - 6 * E + 2 * g3 * E := by
        rw [hGam3_def]; ring
      linarith only [hGam_E, hrw]
    have hring : 2 * ((n : ℝ) - 1 - 2) * ((j1 : ℝ) + ((j2 : ℝ) + 1) + ((j3 : ℝ) + 1) - 1) +
        ((j1 : ℝ) ^ 2 + ((j2 : ℝ) + 1) ^ 2 + ((j3 : ℝ) + 1) ^ 2) - 1 =
        2 * ((n : ℝ) - 3) +
        (2 * ((n : ℝ) - 3) * ((j1 : ℝ) + (j2 : ℝ) + (j3 : ℝ)) +
          ((j1 : ℝ) ^ 2 + (j2 : ℝ) ^ 2 + (j3 : ℝ) ^ 2)) + 2 * (j2 : ℝ) + 2 * (j3 : ℝ) + 1 := by ring
    have hz2r : (z2 + 2) ^ 2 = z2 ^ 2 + 4 * z2 + 4 := by ring
    have hz3r : (z3 + 2) ^ 2 = z3 ^ 2 + 4 * z3 + 4 := by ring
    have hsr_rw : 2 * (sr ^ 2 - 3) = 2 * ((n : ℝ) - 3) := by rw [hsr_sq]
    by_cases hphi0 : 0 ≤ phi
    · -- S2_23, φ ≥ 0
      have hQ_p : 3.375 * sh * t ^ 2 * sr ^ 2 + 6 * E ≤ Q := by
        have h1 := (hQE_pos hphi0).1
        have hshX2_eq : 3.375 * sh * X ^ 2 = 3.375 * sh * t ^ 2 * sr ^ 2 := by rw [hX_tsr]; ring
        linarith only [h1, hshX2_eq]
      have hk2_sq_E : k2 ^ 2 * E ≤ 2 * (n : ℝ) + 4 * X := by
        have h1 := mul_le_mul_of_nonneg_left (hQE_pos hphi0).2 (sq_nonneg k1')
        have h2 : k1' ^ 2 * ((27 / 8 + 27 / 16 * d2 + 2.915 * d2 ^ 2) * sh * X ^ 2 / (n : ℝ)) =
            (n : ℝ) * ((2 / 3 + (1 - phi) * d2 / 2) ^ 2 * (1 + 3 * phi ^ 2) *
              (27 / 8 + 27 / 16 * d2 + 2.915 * d2 ^ 2)) := by
          dsimp [k1']; rw [hs1_phi, hsh_def, hX_def]; field_simp [ne_of_gt hd2_pos, ne_of_gt hn_pos]
        have hp' := mul_le_mul_of_nonneg_left (poly_k1E_pos hphi0 hphi_hi hd2_pos.le (by linarith only [hd2_sharp])) hn_pos.le
        have h4 : (n : ℝ) * (2 + 4 * d2) = 2 * (n : ℝ) + 4 * X := by rw [hX_def]; ring
        have hk21 : k2 ^ 2 ≤ k1' ^ 2 := by
          have ha : k2 ≤ k1' := div_le_div_of_nonneg_right hs2_lt_s1.le hd2_pos.le
          have hb : 0 ≤ k2 := div_nonneg hs2_pos.le hd2_pos.le
          nlinarith only [ha, hb]
        have hk2E := mul_le_mul_of_nonneg_right hk21 hE_pos.le
        linarith only [h1, h2, hp', h4, hk2E]
      have hz23_sq : z2 ^ 2 + z3 ^ 2 ≤ 2 * (n : ℝ) * E + 4 * X * E := by
        have h1 : z2 ^ 2 + z3 ^ 2 ≤ (z2 + z3) ^ 2 := by nlinarith only [hz2_nn, hz3_nn]
        have h2 : (z2 + z3) ^ 2 ≤ (k2 * E) ^ 2 := by nlinarith only [hz2_nn, hz3_nn, hz23_le]
        have h3 : (k2 * E) ^ 2 = (k2 ^ 2 * E) * E := by ring
        have h4 := mul_le_mul_of_nonneg_right hk2_sq_E hE_pos.le
        have h5 : (2 * (n : ℝ) + 4 * X) * E = 2 * (n : ℝ) * E + 4 * X * E := by ring
        linarith only [h1, h2, h3, h4, h5]
      have h4z23 : 4 * (z2 + z3) ≤ 4 * 0.7001 * (sr / t) * E := by
        have h1 : k2 ≤ 0.7001 * (sr / t) := by
          rw [hk2_sr]; nlinarith only [hs2_sharp, div_nonneg hsr_pos.le ht0.le]
        have h2 := mul_le_mul_of_nonneg_right h1 hE_pos.le
        linarith only [hz23_le, h2]
      have hg3_lb : -6.668 * X ≤ 2 * g3 := by
        rw [hg3_phi]
        have h1 : -6.668 * X * (2 * s3 u w) ≤ 2 * (-3 * (1 + phi) * X) := by
          nlinarith only [hphi_hi, hs3_sharp, hX_pos]
        have h2 : 2 * (-3 * (1 + phi) * X / (2 * s3 u w)) =
            2 * (-3 * (1 + phi) * X) / (2 * s3 u w) := by ring
        rw [h2, le_div_iff₀ (by positivity)]
        exact h1
      have hg1_ub : -4.5 * X ≤ -2 * g1 := by
        rw [hg1_phi]
        have hs1_lo : 2 / 3 ≤ s1 u w := by rw [hs1_phi]; nlinarith only [hphi_hi, hd2_pos]
        have h1 : 2 * (3 * (1 - phi) * X) ≤ 4.5 * X * (2 * s1 u w) := by
          nlinarith only [hphi0, hs1_lo, hX_pos]
        have h2 : 2 * (3 * (1 - phi) * X / (2 * s1 u w)) =
            2 * (3 * (1 - phi) * X) / (2 * s1 u w) := by ring
        have h3 : 2 * (3 * (1 - phi) * X) / (2 * s1 u w) ≤ 4.5 * X :=
          (div_le_iff₀ (by positivity)).2 h1
        linarith only [h2, h3]
      have hg3E : -6.668 * X * E ≤ 2 * g3 * E := mul_le_mul_of_nonneg_right hg3_lb hE_pos.le
      have hnum := num_II2_S23p hsr_ge ht0 hsh_lo hsh_hi hE1 hE_lb_3067 hE_ub_3751
      apply ge_D_of_psi_gt_one_univ (by omega) _ hnum
      push_cast at hA0r hA3 hpi ⊢
      have hgoal_rw1 : (-2 - 10.668 * t * sr) * E = -2 * E - 10.668 * X * E := by rw [hX_tsr]; ring
      have hgoal_rw2 : 4.5 * t * sr = 4.5 * X := by rw [hX_tsr]; ring
      linarith only [hA0r, hA3, hring, hz2r, hz3r, hpi, hB1_Tr, hB2_Q, hB3_Q, hQ_p,
        hGam_exp, hsq_nn, hj2, hj3, heps2_lo, heps3_lo, h2g23, hg1_ub, hg3E, hz23_sq,
        h4z23, hsr_rw, hgoal_rw1, hgoal_rw2]
    · -- S2_23, φ < 0
      push Not at hphi0
      have hs2_le23 : s2 u w ≤ 2 / 3 := by rw [hs2_phi]; nlinarith only [hphi0, hd2_pos]
      have hE_ub_3405 : E ≤ 3.405 * sh * t ^ 2 := by
        have h1 := (hQE_neg hphi0).2
        have h2 : 27 / 8 + 2.915 * d2 ^ 2 ≤ 3.405 := by nlinarith only [hd2_pos, hd2_sharp]
        have hshX2 : sh * X ^ 2 / (n : ℝ) = sh * t ^ 2 := by
          rw [hX_tsr, ← hsr_sq]; field_simp [ne_of_gt hsr_pos]
        have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (by linarith only [hsh_lo]) (sq_nonneg t))
        have hrw : (27 / 8 + 2.915 * d2 ^ 2) * sh * X ^ 2 / (n : ℝ) =
            (27 / 8 + 2.915 * d2 ^ 2) * (sh * t ^ 2) := by rw [← hshX2]; ring
        have hrw2 : 3.405 * (sh * t ^ 2) = 3.405 * sh * t ^ 2 := by ring
        linarith only [h1, hrw, hrw2, h3]
      have hk2_sq_E : k2 ^ 2 * E ≤ 2 * (n : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left (hQE_neg hphi0).2 (sq_nonneg k2)
        have h2 : k2 ^ 2 * ((27 / 8 + 2.915 * d2 ^ 2) * sh * X ^ 2 / (n : ℝ)) =
            (n : ℝ) * ((2 / 3 + phi * d2) ^ 2 * (1 + 3 * phi ^ 2) * (27 / 8 + 2.915 * d2 ^ 2)) := by
          dsimp [k2]; rw [hs2_phi, hsh_def, hX_def]; field_simp [ne_of_gt hd2_pos, ne_of_gt hn_pos]
        have hp' := mul_le_mul_of_nonneg_left (poly_k2E_neg hphi_lo hphi0.le hd2_pos.le (by linarith only [hd2_sharp])) hn_pos.le
        have hphi_d : 4.2 * phi * d2 ≤ 0 := by nlinarith only [hphi0, hd2_pos]
        nlinarith only [h1, h2, hp', hphi_d, hn_pos]
      have hz23_sq : z2 ^ 2 + z3 ^ 2 ≤ 2 * (n : ℝ) * E := by
        have h1 : z2 ^ 2 + z3 ^ 2 ≤ (z2 + z3) ^ 2 := by nlinarith only [hz2_nn, hz3_nn]
        have h2 : (z2 + z3) ^ 2 ≤ (k2 * E) ^ 2 := by nlinarith only [hz2_nn, hz3_nn, hz23_le]
        have h3 : (k2 * E) ^ 2 = (k2 ^ 2 * E) * E := by ring
        have h4 := mul_le_mul_of_nonneg_right hk2_sq_E hE_pos.le
        linarith only [h1, h2, h3, h4]
      have h4z23 : 4 * (z2 + z3) ≤ (8 / 3) * (sr / t) * E := by
        have h1 : k2 ≤ (2 / 3) * (sr / t) := by
          rw [hk2_sr]; nlinarith only [hs2_le23, div_nonneg hsr_pos.le ht0.le]
        have h2 := mul_le_mul_of_nonneg_right h1 hE_pos.le
        linarith only [hz23_le, h2]
      have hg3_lb : -5.001 * X ≤ 2 * g3 := by
        rw [hg3_phi]
        have h1 : -5.001 * X * (2 * s3 u w) ≤ 2 * (-3 * (1 + phi) * X) := by
          nlinarith only [hphi0, hs3_sharp, hX_pos]
        have h2 : 2 * (-3 * (1 + phi) * X / (2 * s3 u w)) =
            2 * (-3 * (1 + phi) * X) / (2 * s3 u w) := by ring
        rw [h2, le_div_iff₀ (by positivity)]
        exact h1
      have hg1_ub : -6 * X ≤ -2 * g1 := by
        rw [hg1_phi]
        have hs1_lo : 2 / 3 ≤ s1 u w := by rw [hs1_phi]; nlinarith only [hphi_hi, hd2_pos]
        have h1 : 2 * (3 * (1 - phi) * X) ≤ 6 * X * (2 * s1 u w) := by
          nlinarith only [hphi_lo, hs1_lo, hX_pos]
        have h2 : 2 * (3 * (1 - phi) * X / (2 * s1 u w)) =
            2 * (3 * (1 - phi) * X) / (2 * s1 u w) := by ring
        have h3 : 2 * (3 * (1 - phi) * X) / (2 * s1 u w) ≤ 6 * X :=
          (div_le_iff₀ (by positivity)).2 h1
        linarith only [h2, h3]
      have hg3E : -5.001 * X * E ≤ 2 * g3 * E := mul_le_mul_of_nonneg_right hg3_lb hE_pos.le
      have hnum := num_II2_S23m hsr_ge ht0 hsh_lo hsh_hi hE_pos hE1 hE_lb_3067 hE_ub_3405
      apply ge_D_of_psi_gt_one_univ (by omega) _ hnum
      push_cast at hA0r hA3 hpi ⊢
      have hgoal_rw1 : (-2 - 5.001 * t * sr) * E = -2 * E - 5.001 * X * E := by rw [hX_tsr]; ring
      have hgoal_rw2 : 6 * t * sr = 6 * X := by rw [hX_tsr]; ring
      linarith only [hA0r, hA3, hring, hz2r, hz3r, hpi, hB1_Tr, hB2_Q, hB3_Q, hQ_all,
        hGam_exp, hsq_nn, hj2, hj3, heps2_lo, heps3_lo, h2g23, hg1_ub, hg3E, hz23_sq,
        h4z23, hsr_rw, hgoal_rw1, hgoal_rw2]


end

end CheeseCutM
