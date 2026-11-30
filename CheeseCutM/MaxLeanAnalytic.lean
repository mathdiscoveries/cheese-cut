/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CheeseCutM.MaxLeanCaseII1
public import CheeseCutM.MaxLeanCaseII2

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Unconditional Analytic Theorem A for All `n ≥ 33`

Lowers the pure-analytic proof of Theorem A in `CheeseCutM.TheoremA` from `n ≥ 700`
all the way to `n ≥ 33`, closing the entire `33 ≤ n ≤ 699` gap with ZERO external
compute certificates and ZERO finite-case BSP trees:

* `theorem_A_ge_33`: for every `n ≥ 33` and every `(u, w)` with `u > 0`, `w > 0`,
  `u + 2w ≤ 3 rad n`, either `B₁(u, w) + B₂(u, w) + B₃(u, w) ≥ D(n)`, or `n` is even
  and `(u, w) ∈ K((n - 4)/2)`.
* `theorem_A_upper_bound_ge_33`: EVERY nonzero real plane cuts at most `F(n)` open
  unit cubes of `[0, n]³` for all `n ≥ 33`.
-/

@[expose] public section

namespace CheeseCutM

noncomputable section

/-! ### Main Theorem A for All `n ≥ 33` -/

/-- **Unconditional Theorem A for all `n ≥ 33` (`theorem_A_ge_33`):**
For every `n ≥ 33` and every `(u, w)` with `u > 0`, `w > 0`, `u + 2w ≤ 3 rad n`:
either `B₁(u, w) + B₂(u, w) + B₃(u, w) ≥ D(n)`, or `n` is even and `(u, w) ∈ K((n - 4)/2)`. -/
theorem theorem_A_ge_33 (n : ℕ) (hn : 33 ≤ n) (u w : ℝ)
    (hu : 0 < u) (hw : 0 < w) (hcone : u + 2 * w ≤ 3 * rad n) :
    D n ≤ B1 n u w + B2 n u w + B3 n u w ∨ (Even n ∧ inK ((n - 4) / 2) u w) := by
  have hn_r : (33 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr_pos : 0 < rad n := rad_pos n
  have hr_lt : rad n < 0.0872 := by
    have hsq : (rad n) ^ 2 < (0.0872 : ℝ) ^ 2 := by
      rw [rad_sq, div_lt_iff₀ (by positivity)]; nlinarith only [hn_r]
    nlinarith only [hsq, hr_pos]
  let sr : ℝ := Real.sqrt (n : ℝ)
  have hsr_pos : 0 < sr := Real.sqrt_pos.2 (by linarith only [hn_r])
  have hsr_sq : sr ^ 2 = (n : ℝ) := Real.sq_sqrt (by linarith only [hn_r])
  have hsr_ge : 5.7445 ≤ sr := by
    have hsq : (5.7445 : ℝ) ^ 2 ≤ sr ^ 2 := by rw [hsr_sq]; linarith only [hn_r]
    nlinarith only [hsq, hsr_pos]
  have h3nr : 3 * (n : ℝ) * rad n < 1.633 * sr := by
    have hsq : (3 * (n : ℝ) * rad n) ^ 2 < (1.633 * sr) ^ 2 := by
      have h1 : (3 * (n : ℝ) * rad n) ^ 2 = 9 * (n : ℝ) ^ 2 * (rad n) ^ 2 := by ring
      rw [h1, rad_sq]
      have h2 : (1.633 * sr) ^ 2 = 1.633 ^ 2 * (n : ℝ) := by rw [mul_pow, hsr_sq]
      rw [h2, mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith only [hn_r]
    nlinarith only [hsq, hr_pos, hn_r, hsr_pos]
  have hs1_eq : s1 u w = 2 / 3 + (2 * u + w) / 3 := by unfold s1 x1; ring
  have hs2_eq : s2 u w = 2 / 3 + (w - u) / 3 := by unfold s2 x2; ring
  have hs3_eq : s3 u w = 2 / 3 - (u + 2 * w) / 3 := by unfold s3 x3; ring
  have hs1_hi : s1 u w ≤ 0.8411 := by linarith only [hs1_eq, hu, hw, hcone, hr_lt]
  have hs2_hi : s2 u w ≤ 0.7103 := by linarith only [hs2_eq, hu, hw, hcone, hr_lt]
  have hs3_lo : 0.5794 ≤ s3 u w := by linarith only [hs3_eq, hcone, hr_lt]
  have hs3_lt_s2 : s3 u w < s2 u w := by linarith only [hs3_eq, hs2_eq, hu, hw]
  have hs2_lt_s1 : s2 u w < s1 u w := by linarith only [hs2_eq, hs1_eq, hu, hw]
  have hs3_pos : 0 < s3 u w := by linarith only [hs3_lo]
  have hs2_pos : 0 < s2 u w := lt_trans hs3_pos hs3_lt_s2
  have hs1_pos : 0 < s1 u w := lt_trans hs2_pos hs2_lt_s1
  have hx1_pos : 0 < x1 u w := by unfold s1 at hs1_hi; linarith only [hs1_hi]
  have hx12 : x1 u w < x2 u w := by unfold x1 x2; linarith only [hu]
  have hx23 : x2 u w < x3 u w := by unfold x2 x3; linarith only [hw]
  have hx2_pos : 0 < x2 u w := lt_trans hx1_pos hx12
  -- Opaque free variables (prevents tactic blow-up)
  obtain ⟨eta1, heta1_def⟩ : ∃ x : ℝ, x = (2 * u + w) / 3 := ⟨_, rfl⟩
  obtain ⟨eta2, heta2_def⟩ : ∃ x : ℝ, x = (w - u) / 3 := ⟨_, rfl⟩
  obtain ⟨eta3, heta3_def⟩ : ∃ x : ℝ, x = -(u + 2 * w) / 3 := ⟨_, rfl⟩
  obtain ⟨d2, hd2_def⟩ : ∃ x : ℝ, x = u + w := ⟨_, rfl⟩
  obtain ⟨g1, hg1_def⟩ : ∃ x : ℝ, x = 3 * (n : ℝ) * eta1 / s1 u w := ⟨_, rfl⟩
  obtain ⟨g2, hg2_def⟩ : ∃ x : ℝ, x = 3 * (n : ℝ) * eta2 / s2 u w := ⟨_, rfl⟩
  obtain ⟨g3, hg3_def⟩ : ∃ x : ℝ, x = 3 * (n : ℝ) * eta3 / s3 u w := ⟨_, rfl⟩
  obtain ⟨Gamma1, hGam1_def⟩ : ∃ x : ℝ, x = ((n : ℝ) - 4) + g1 := ⟨_, rfl⟩
  obtain ⟨Gamma2, hGam2_def⟩ : ∃ x : ℝ, x = ((n : ℝ) - 4) + g2 := ⟨_, rfl⟩
  obtain ⟨Gamma3, hGam3_def⟩ : ∃ x : ℝ, x = ((n : ℝ) - 4) + g3 := ⟨_, rfl⟩
  obtain ⟨j1, hj1_def⟩ : ∃ x : ℤ, x = ⌈g1⌉ := ⟨_, rfl⟩
  obtain ⟨j2, hj2_def⟩ : ∃ x : ℤ, x = ⌈g2⌉ := ⟨_, rfl⟩
  obtain ⟨j3, hj3_def⟩ : ∃ x : ℤ, x = ⌈g3⌉ := ⟨_, rfl⟩
  obtain ⟨J1, hJ1_def⟩ : ∃ x : ℤ, x = (n : ℤ) - 4 + j1 := ⟨_, rfl⟩
  obtain ⟨J2, hJ2_def⟩ : ∃ x : ℤ, x = (n : ℤ) - 4 + j2 := ⟨_, rfl⟩
  obtain ⟨J3, hJ3_def⟩ : ∃ x : ℤ, x = (n : ℤ) - 4 + j3 := ⟨_, rfl⟩
  obtain ⟨eps1, heps1_def⟩ : ∃ x : ℝ, x = (j1 : ℝ) - g1 := ⟨_, rfl⟩
  obtain ⟨eps2, heps2_def⟩ : ∃ x : ℝ, x = (j2 : ℝ) - g2 := ⟨_, rfl⟩
  obtain ⟨eps3, heps3_def⟩ : ∃ x : ℝ, x = (j3 : ℝ) - g3 := ⟨_, rfl⟩
  obtain ⟨z1, hz1_def⟩ : ∃ x : ℝ, x = s1 u w / w * eps1 := ⟨_, rfl⟩
  obtain ⟨z2, hz2_def⟩ : ∃ x : ℝ, x = s2 u w / d2 * eps2 := ⟨_, rfl⟩
  obtain ⟨z3, hz3_def⟩ : ∃ x : ℝ, x = s3 u w / u * eps3 := ⟨_, rfl⟩
  obtain ⟨E, hE_def⟩ : ∃ x : ℝ, x = -(g1 + g2 + g3) := ⟨_, rfl⟩
  obtain ⟨N, hN_def⟩ : ∃ x : ℤ, x = j1 + j2 + j3 := ⟨_, rfl⟩
  obtain ⟨Q, hQ_def⟩ : ∃ x : ℝ, x = g1 ^ 2 + g2 ^ 2 + g3 ^ 2 - 2 * ((n : ℝ) - 3) * E := ⟨_, rfl⟩
  have heta_sum : eta1 + eta2 + eta3 = 0 := by rw [heta1_def, heta2_def, heta3_def]; ring
  have hs1_eta : s1 u w = 2 / 3 + eta1 := by rw [hs1_eq, heta1_def]
  have hs2_eta : s2 u w = 2 / 3 + eta2 := by rw [hs2_eq, heta2_def]
  have hs3_eta : s3 u w = 2 / 3 + eta3 := by rw [hs3_eq, heta3_def]; ring
  have hg1_pos : 0 < g1 := by
    rw [hg1_def]; exact div_pos (by rw [heta1_def]; nlinarith only [hu, hw, hn_r]) hs1_pos
  have hg3_neg : g3 < 0 := by
    rw [hg3_def]; exact div_neg_of_neg_of_pos (by rw [heta3_def]; nlinarith only [hu, hw, hn_r]) hs3_pos
  have hg3_cone : g3 = -(n : ℝ) * (u + 2 * w) / s3 u w := by rw [hg3_def, heta3_def]; ring
  have hGamma1_eq : 2 * gamma1 n u w / s1 u w = Gamma1 := by
    unfold gamma1; rw [gamma_over_s_33 n (by omega) (s1 u w) hs1_pos]
    have h1 : s1 u w - 2 / 3 = eta1 := by linarith only [hs1_eta]
    rw [h1, ← hg1_def, ← hGam1_def]
  have hGamma2_eq : 2 * gamma2 n u w / s2 u w = Gamma2 := by
    unfold gamma2; rw [gamma_over_s_33 n (by omega) (s2 u w) hs2_pos]
    have h2 : s2 u w - 2 / 3 = eta2 := by linarith only [hs2_eta]
    rw [h2, ← hg2_def, ← hGam2_def]
  have hGamma3_eq : 2 * gamma3 n u w / s3 u w = Gamma3 := by
    unfold gamma3; rw [gamma_over_s_33 n (by omega) (s3 u w) hs3_pos]
    have h3 : s3 u w - 2 / 3 = eta3 := by linarith only [hs3_eta]
    rw [h3, ← hg3_def, ← hGam3_def]
  have heps1_lo : 0 ≤ eps1 := by rw [heps1_def, hj1_def]; exact sub_nonneg.2 (Int.le_ceil g1)
  have heps2_lo : 0 ≤ eps2 := by rw [heps2_def, hj2_def]; exact sub_nonneg.2 (Int.le_ceil g2)
  have heps3_lo : 0 ≤ eps3 := by rw [heps3_def, hj3_def]; exact sub_nonneg.2 (Int.le_ceil g3)
  have heps1_hi : eps1 < 1 := by
    rw [heps1_def, hj1_def]; exact sub_lt_iff_lt_add'.2 (Int.ceil_lt_add_one g1)
  have heps2_hi : eps2 < 1 := by
    rw [heps2_def, hj2_def]; exact sub_lt_iff_lt_add'.2 (Int.ceil_lt_add_one g2)
  have heps3_hi : eps3 < 1 := by
    rw [heps3_def, hj3_def]; exact sub_lt_iff_lt_add'.2 (Int.ceil_lt_add_one g3)
  have hJ1_sub : (J1 : ℝ) - Gamma1 = eps1 := by rw [hJ1_def, hGam1_def, heps1_def]; push_cast; ring
  have hJ2_sub : (J2 : ℝ) - Gamma2 = eps2 := by rw [hJ2_def, hGam2_def, heps2_def]; push_cast; ring
  have hJ3_sub : (J3 : ℝ) - Gamma3 = eps3 := by rw [hJ3_def, hGam3_def, heps3_def]; push_cast; ring
  have hg3_lb : -0.452 * (n : ℝ) < g3 := by
    rw [hg3_cone, lt_div_iff₀ hs3_pos]; nlinarith only [hs3_lo, hcone, hr_lt, hn_r, hu, hw]
  have hg3_lt_g2 : g3 < g2 := by
    rw [hg2_def, hg3_def, div_lt_div_iff₀ hs3_pos hs2_pos, heta2_def, heta3_def, hs2_eq, hs3_eq]
    nlinarith only [hu, hw, hn_r]
  have hg3_lt_g1 : g3 < g1 := lt_trans hg3_neg hg1_pos
  have hGamma3_pos : 14 < Gamma3 := by linarith only [hGam3_def, hg3_lb, hn_r]
  have hGamma2_pos : 14 < Gamma2 := by linarith only [hGam2_def, hg3_lt_g2, hg3_lb, hn_r]
  have hGamma1_pos : 14 < Gamma1 := by linarith only [hGam1_def, hg1_pos, hn_r]
  have hJ1_ge : 1 ≤ J1 := by
    have : (1 : ℝ) < (J1 : ℝ) := by linarith only [hJ1_sub, hGamma1_pos, heps1_lo]
    exact_mod_cast this.le
  have hJ2_ge : 1 ≤ J2 := by
    have : (1 : ℝ) < (J2 : ℝ) := by linarith only [hJ2_sub, hGamma2_pos, heps2_lo]
    exact_mod_cast this.le
  have hJ3_ge : 1 ≤ J3 := by
    have : (1 : ℝ) < (J3 : ℝ) := by linarith only [hJ3_sub, hGamma3_pos, heps3_lo]
    exact_mod_cast this.le
  have hn1 : 1 ≤ n := by omega
  -- Step 0: B_k ≥ T2(J_k) and B_k ≥ T2(J_k + 1) - (z_k + 2)^2 / 4
  have hB1_T : T2 J1 ≤ B1 n u w := by
    have hlt : ((J1.toNat - 1 : ℕ) : ℝ) < 2 * gamma1 n u w / (x2 u w + x3 u w) := by
      have hx23_s : x2 u w + x3 u w = s1 u w := by unfold s1 x1 x2 x3; ring
      rw [hx23_s, hGamma1_eq]
      have hcast : ((J1.toNat - 1 : ℕ) : ℝ) = (J1 : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ J1.toNat)]; push_cast
        have : (J1.toNat : ℤ) = J1 := Int.toNat_of_nonneg (by omega)
        exact_mod_cast congrArg (fun x : ℤ => x - 1) this
      linarith only [hcast, hJ1_sub, heps1_hi]
    have hfull := cor_P1_full_of_lt hx2_pos hx23.le hlt
    have hG := G1_le_B1 hn1 hx1_pos hu.le hw.le (J1.toNat - 1)
    unfold G1 at hG; rw [Gval_of_full hfull] at hG
    have heq : ((J1.toNat - 1 : ℕ) : ℤ) + 1 = J1 := by omega
    rwa [heq] at hG
  have hB2_T : T2 J2 ≤ B2 n u w := by
    have hlt : ((J2.toNat - 1 : ℕ) : ℝ) < 2 * gamma2 n u w / (x1 u w + x3 u w) := by
      have hx13_s : x1 u w + x3 u w = s2 u w := by unfold s2 x1 x2 x3; ring
      rw [hx13_s, hGamma2_eq]
      have hcast : ((J2.toNat - 1 : ℕ) : ℝ) = (J2 : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ J2.toNat)]; push_cast
        have : (J2.toNat : ℤ) = J2 := Int.toNat_of_nonneg (by omega)
        exact_mod_cast congrArg (fun x : ℤ => x - 1) this
      linarith only [hcast, hJ2_sub, heps2_hi]
    have hfull := cor_P1_full_of_lt hx1_pos (le_trans hx12.le hx23.le) hlt
    have hG := G2_le_B2 hn1 hx1_pos hu.le hw.le (J2.toNat - 1)
    unfold G2 at hG; rw [Gval_of_full hfull] at hG
    have heq : ((J2.toNat - 1 : ℕ) : ℤ) + 1 = J2 := by omega
    rwa [heq] at hG
  have hB3_T : T2 J3 ≤ B3 n u w := by
    have hlt : ((J3.toNat - 1 : ℕ) : ℝ) < 2 * gamma3 n u w / (x1 u w + x2 u w) := by
      have hx12_s : x1 u w + x2 u w = s3 u w := by unfold s3 x1 x2 x3; ring
      rw [hx12_s, hGamma3_eq]
      have hcast : ((J3.toNat - 1 : ℕ) : ℝ) = (J3 : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ J3.toNat)]; push_cast
        have : (J3.toNat : ℤ) = J3 := Int.toNat_of_nonneg (by omega)
        exact_mod_cast congrArg (fun x : ℤ => x - 1) this
      linarith only [hcast, hJ3_sub, heps3_hi]
    have hfull := cor_P1_full_of_lt hx1_pos hx12.le hlt
    have hG := G3_le_B3 hn1 hx1_pos hu.le hw.le (J3.toNat - 1)
    unfold G3 at hG; rw [Gval_of_full hfull] at hG
    have heq : ((J3.toNat - 1 : ℕ) : ℤ) + 1 = J3 := by omega
    rwa [heq] at hG
  have hB1_Q : (T2 (J1 + 1) : ℝ) - (z1 + 2) ^ 2 / 4 ≤ (B1 n u w : ℝ) := by
    have hq := cor_P1_quad_bound (g := gamma1 n u w) hx2_pos hx23 J1.toNat
    have hG : (G1 n u w J1.toNat : ℝ) ≤ (B1 n u w : ℝ) := by
      exact_mod_cast G1_le_B1 hn1 hx1_pos hu.le hw.le J1.toNat
    have heqJ : (J1.toNat : ℤ) = J1 := Int.toNat_of_nonneg (by omega)
    have heqJr : (J1.toNat : ℝ) = (J1 : ℝ) := by exact_mod_cast heqJ
    have hsum : x2 u w + x3 u w = s1 u w := by unfold s1 x1 x2 x3; ring
    have hdiff : x3 u w - x2 u w = w := by unfold x2 x3; ring
    rw [heqJ] at hq; dsimp only at hq
    rw [hsum, hdiff, hGamma1_eq, heqJr, hJ1_sub, ← hz1_def] at hq
    unfold G1 at hG; linarith only [hq, hG]
  have hB2_Q : (T2 (J2 + 1) : ℝ) - (z2 + 2) ^ 2 / 4 ≤ (B2 n u w : ℝ) := by
    have hq := cor_P1_quad_bound (g := gamma2 n u w) hx1_pos (lt_trans hx12 hx23) J2.toNat
    have hG : (G2 n u w J2.toNat : ℝ) ≤ (B2 n u w : ℝ) := by
      exact_mod_cast G2_le_B2 hn1 hx1_pos hu.le hw.le J2.toNat
    have heqJ : (J2.toNat : ℤ) = J2 := Int.toNat_of_nonneg (by omega)
    have heqJr : (J2.toNat : ℝ) = (J2 : ℝ) := by exact_mod_cast heqJ
    have hsum : x1 u w + x3 u w = s2 u w := by unfold s2 x1 x2 x3; ring
    have hdiff : x3 u w - x1 u w = d2 := by unfold x1 x3; rw [hd2_def]; ring
    rw [heqJ] at hq; dsimp only at hq
    rw [hsum, hdiff, hGamma2_eq, heqJr, hJ2_sub, ← hz2_def] at hq
    unfold G2 at hG; linarith only [hq, hG]
  have hB3_Q : (T2 (J3 + 1) : ℝ) - (z3 + 2) ^ 2 / 4 ≤ (B3 n u w : ℝ) := by
    have hq := cor_P1_quad_bound (g := gamma3 n u w) hx1_pos hx12 J3.toNat
    have hG : (G3 n u w J3.toNat : ℝ) ≤ (B3 n u w : ℝ) := by
      exact_mod_cast G3_le_B3 hn1 hx1_pos hu.le hw.le J3.toNat
    have heqJ : (J3.toNat : ℤ) = J3 := Int.toNat_of_nonneg (by omega)
    have heqJr : (J3.toNat : ℝ) = (J3 : ℝ) := by exact_mod_cast heqJ
    have hsum : x1 u w + x2 u w = s3 u w := by unfold s3 x1 x2 x3; ring
    have hdiff : x2 u w - x1 u w = u := by unfold x1 x2; ring
    rw [heqJ] at hq; dsimp only at hq
    rw [hsum, hdiff, hGamma3_eq, heqJr, hJ3_sub, ← hz3_def] at hq
    unfold G3 at hG; linarith only [hq, hG]
  -- Case I (`N ≥ 1`)
  by_cases hN1 : 1 ≤ N
  · have hg1' : g1 = 3 * (n : ℝ) * ((2 * u + w) / 3) / s1 u w := by rw [hg1_def, heta1_def]
    have hg3' : g3 = 3 * (n : ℝ) * (-(u + 2 * w) / 3) / s3 u w := by rw [hg3_def, heta3_def]
    rcases caseI_ge_33 hn hu hw hr_lt hcone hg1' hg3' hg1_pos hg3_neg hj1_def hj3_def
        (by rw [← hJ1_def]; exact hJ1_ge) (by rw [← hJ2_def]; exact hJ2_ge)
        (by rw [← hJ3_def]; exact hJ3_ge) (by rw [← hN_def]; exact hN1) with hD | hK
    · left; rw [← hJ1_def, ← hJ2_def, ← hJ3_def] at hD; omega
    · right; exact hK
  -- Case II (`N ≤ 0`)
  · left
    push Not at hN1
    have hE_eq : E = (9 * (n : ℝ) / 2) *
        (eta1 ^ 2 / s1 u w + eta2 ^ 2 / s2 u w + eta3 ^ 2 / s3 u w) := by
      have k1 : eta1 / s1 u w = (3 / 2) * eta1 - (3 / 2) * eta1 ^ 2 / s1 u w := by
        field_simp [ne_of_gt hs1_pos]; rw [hs1_eta]; ring
      have k2 : eta2 / s2 u w = (3 / 2) * eta2 - (3 / 2) * eta2 ^ 2 / s2 u w := by
        field_simp [ne_of_gt hs2_pos]; rw [hs2_eta]; ring
      have k3 : eta3 / s3 u w = (3 / 2) * eta3 - (3 / 2) * eta3 ^ 2 / s3 u w := by
        field_simp [ne_of_gt hs3_pos]; rw [hs3_eta]; ring
      rw [hE_def, hg1_def, hg2_def, hg3_def]
      have hfac : 3 * (n : ℝ) * eta1 / s1 u w + 3 * (n : ℝ) * eta2 / s2 u w +
          3 * (n : ℝ) * eta3 / s3 u w =
          3 * (n : ℝ) * (eta1 / s1 u w + eta2 / s2 u w + eta3 / s3 u w) := by ring
      rw [hfac, k1, k2, k3]
      have hsum3 : (3 / 2) * eta1 - (3 / 2) * eta1 ^ 2 / s1 u w +
          ((3 / 2) * eta2 - (3 / 2) * eta2 ^ 2 / s2 u w) +
          ((3 / 2) * eta3 - (3 / 2) * eta3 ^ 2 / s3 u w) =
          -(3 / 2) * (eta1 ^ 2 / s1 u w + eta2 ^ 2 / s2 u w + eta3 ^ 2 / s3 u w) := by
        linear_combination (3 / 2) * heta_sum
      rw [hsum3]; ring
    have hE_pos : 0 < E := by
      rw [hE_eq]
      have h1 : 0 < eta1 ^ 2 / s1 u w :=
        div_pos (sq_pos_of_pos (by rw [heta1_def]; linarith only [hu, hw])) hs1_pos
      have h2 : 0 ≤ eta2 ^ 2 / s2 u w := div_nonneg (sq_nonneg _) hs2_pos.le
      have h3 : 0 ≤ eta3 ^ 2 / s3 u w := div_nonneg (sq_nonneg _) hs3_pos.le
      nlinarith only [hn_r, h1, h2, h3]
    have hN_eq : (N : ℝ) = eps1 + eps2 + eps3 - E := by
      rw [hN_def, heps1_def, heps2_def, heps3_def, hE_def]; push_cast; ring
    have hQ_eq : Q = 9 * (n : ℝ) ^ 2 *
        (eta1 ^ 2 * ((1 - s1 u w) / s1 u w ^ 2) +
         eta2 ^ 2 * ((1 - s2 u w) / s2 u w ^ 2) +
         eta3 ^ 2 * ((1 - s3 u w) / s3 u w ^ 2)) + 6 * E := by
      rw [hQ_def, hE_eq, hg1_def, hg2_def, hg3_def]
      field_simp [ne_of_gt hs1_pos, ne_of_gt hs2_pos, ne_of_gt hs3_pos]; ring
    have hA3 : 2 * ((n : ℝ) - 3) * (N : ℝ) + ((j1 : ℝ) ^ 2 + (j2 : ℝ) ^ 2 + (j3 : ℝ) ^ 2) =
        Q + 2 * ((Gamma1 + 1) * eps1 + (Gamma2 + 1) * eps2 + (Gamma3 + 1) * eps3) +
          (eps1 ^ 2 + eps2 ^ 2 + eps3 ^ 2) := by
      have hj1' : (j1 : ℝ) = g1 + eps1 := by linarith only [heps1_def]
      have hj2' : (j2 : ℝ) = g2 + eps2 := by linarith only [heps2_def]
      have hj3' : (j3 : ℝ) = g3 + eps3 := by linarith only [heps3_def]
      rw [hN_eq, hj1', hj2', hj3', hQ_def, hGam1_def, hGam2_def, hGam3_def, hE_def]; ring
    have hd2_pos : 0 < d2 := by linarith only [hd2_def, hu, hw]
    obtain ⟨X, hX_def⟩ : ∃ x : ℝ, x = (n : ℝ) * d2 := ⟨_, rfl⟩
    obtain ⟨phi, hphi_def⟩ : ∃ x : ℝ, x = eta2 / d2 := ⟨_, rfl⟩
    obtain ⟨sh, hsh_def⟩ : ∃ x : ℝ, x = 1 + 3 * phi ^ 2 := ⟨_, rfl⟩
    obtain ⟨t, ht_def⟩ : ∃ x : ℝ, x = X / sr := ⟨_, rfl⟩
    have hphi_lo : -1 / 3 ≤ phi := by
      rw [hphi_def, heta2_def, hd2_def, le_div_iff₀ (by linarith only [hu, hw] : 0 < u + w)]
      linarith only [hw]
    have hphi_hi : phi ≤ 1 / 3 := by
      rw [hphi_def, heta2_def, hd2_def, div_le_iff₀ (by linarith only [hu, hw] : 0 < u + w)]
      linarith only [hu]
    obtain ⟨heta1_p, heta2_p, heta3_p, hpow2, hpow3, hpow4⟩ :=
      eta_pow_identities hd2_def (ne_of_gt hd2_pos) heta1_def heta2_def heta3_def hphi_def hsh_def
    have hs1_phi : s1 u w = 2 / 3 + (1 - phi) * d2 / 2 := by rw [hs1_eta, heta1_p]
    have hs2_phi : s2 u w = 2 / 3 + phi * d2 := by rw [hs2_eta, heta2_p]
    have hs3_phi : s3 u w = 2 / 3 - (1 + phi) * d2 / 2 := by rw [hs3_eta, heta3_p]; ring
    have hg1_phi : g1 = 3 * (1 - phi) * X / (2 * s1 u w) := by
      rw [hg1_def, heta1_p, hX_def]; ring
    have hg2_phi : g2 = 3 * phi * X / s2 u w := by
      rw [hg2_def, heta2_p, hX_def]; ring
    have hg3_phi : g3 = -3 * (1 + phi) * X / (2 * s3 u w) := by
      rw [hg3_def, heta3_p, hX_def]; ring
    have hE_ub_exact : E ≤ (9 / (4 * s3 u w)) * sh * X ^ 2 / (n : ℝ) := by
      rw [hE_eq]
      have h1 : eta1 ^ 2 / s1 u w ≤ eta1 ^ 2 / s3 u w :=
        div_le_div_of_nonneg_left (sq_nonneg _) hs3_pos (le_trans hs3_lt_s2.le hs2_lt_s1.le)
      have h2 : eta2 ^ 2 / s2 u w ≤ eta2 ^ 2 / s3 u w :=
        div_le_div_of_nonneg_left (sq_nonneg _) hs3_pos hs3_lt_s2.le
      have hsum : eta1 ^ 2 / s1 u w + eta2 ^ 2 / s2 u w + eta3 ^ 2 / s3 u w ≤
          (eta1 ^ 2 + eta2 ^ 2 + eta3 ^ 2) / s3 u w := by rw [add_div, add_div]; linarith only [h1, h2]
      rw [hpow2] at hsum
      have hstep := mul_le_mul_of_nonneg_left hsum (by linarith only [hn_r] : 0 ≤ 9 * (n : ℝ) / 2)
      have hrw : 9 * (n : ℝ) / 2 * (sh * d2 ^ 2 / 2 / s3 u w) =
          9 / (4 * s3 u w) * sh * X ^ 2 / (n : ℝ) := by
        rw [hX_def]; field_simp [ne_of_gt hs3_pos, show (n : ℝ) ≠ 0 by linarith only [hn_r]]; ring
      linarith only [hstep, hrw]
    have hE_lb_exact : (9 / (4 * s1 u w)) * sh * X ^ 2 / (n : ℝ) ≤ E := by
      rw [hE_eq]
      have h2 : eta2 ^ 2 / s1 u w ≤ eta2 ^ 2 / s2 u w :=
        div_le_div_of_nonneg_left (sq_nonneg _) hs2_pos hs2_lt_s1.le
      have h3 : eta3 ^ 2 / s1 u w ≤ eta3 ^ 2 / s3 u w :=
        div_le_div_of_nonneg_left (sq_nonneg _) hs3_pos (le_trans hs3_lt_s2.le hs2_lt_s1.le)
      have hsum : (eta1 ^ 2 + eta2 ^ 2 + eta3 ^ 2) / s1 u w ≤
          eta1 ^ 2 / s1 u w + eta2 ^ 2 / s2 u w + eta3 ^ 2 / s3 u w := by
        rw [add_div, add_div]; linarith only [h2, h3]
      rw [hpow2] at hsum
      have hstep := mul_le_mul_of_nonneg_left hsum (by linarith only [hn_r] : 0 ≤ 9 * (n : ℝ) / 2)
      have hrw : 9 * (n : ℝ) / 2 * (sh * d2 ^ 2 / 2 / s1 u w) =
          9 / (4 * s1 u w) * sh * X ^ 2 / (n : ℝ) := by
        rw [hX_def]; field_simp [ne_of_gt hs1_pos, show (n : ℝ) ≠ 0 by linarith only [hn_r]]; ring
      linarith only [hstep, hrw]
    have heta3_lo : -0.0872 ≤ eta3 := by rw [heta3_def]; linarith only [hcone, hr_lt]
    obtain ⟨hQE_pos, hQE_neg⟩ :=
      Q_E_tangent_bounds hn hs1_eta hs2_eta hs3_eta hs1_pos hs2_pos hs3_pos hs1_hi hs3_lo
        hs3_lt_s2 hs2_lt_s1 heta3_lo hd2_pos hX_def hphi_lo hphi_hi hsh_def hpow2 hpow3 hpow4
        hE_eq hQ_eq
    by_cases hE1 : 1 ≤ E
    · obtain ⟨hS1_1, hS1_2, hS1_3⟩ :=
        S1_lower_bounds (n := n) (B1v := B1 n u w) (B2v := B2 n u w) (B3v := B3 n u w)
          (j1 := j1) (j2 := j2) (j3 := j3) (g1 := g1) (g2 := g2) (g3 := g3)
          (Gamma1 := Gamma1) (Gamma2 := Gamma2) (Gamma3 := Gamma3)
          (eps1 := eps1) (eps2 := eps2) (eps3 := eps3) (z1 := z1) (z2 := z2) (z3 := z3) (Q := Q)
          (by omega)
          (by rw [← hJ1_def]; exact hJ1_ge) (by rw [← hJ2_def]; exact hJ2_ge)
          (by rw [← hJ3_def]; exact hJ3_ge)
          (by rw [← hJ1_def]; exact hB1_T) (by rw [← hJ2_def]; exact hB2_T)
          (by rw [← hJ3_def]; exact hB3_T)
          (by rw [← hJ1_def]; exact hB1_Q) (by rw [← hJ2_def]; exact hB2_Q)
          (by rw [← hJ3_def]; exact hB3_Q)
          (by linarith only [heps1_def]) (by linarith only [heps2_def])
          (by linarith only [heps3_def]) (by rw [← hN_def]; exact hA3)
      exact caseII1_ge_33 hn hu hw hcone hr_lt h3nr hsr_ge hsr_sq ht_def hd2_def hd2_pos hX_def
        hphi_lo hphi_hi hsh_def hs1_phi hs2_phi hs3_phi hs1_hi hs2_hi hs3_lo hs3_lt_s2 hs2_lt_s1
        hg1_phi hg2_phi hg3_phi hg3_cone hGam1_def hGam2_def hGam3_def
        heps1_lo heps1_hi heps2_lo heps2_hi heps3_lo heps3_hi hz1_def hz2_def hz3_def
        hE1 hE_ub_exact hQE_pos hQE_neg hS1_1 hS1_2 hS1_3
    · push Not at hE1
      exact caseII2_ge_33 (j1 := j1) (j2 := j2) (j3 := j3) (eps1 := eps1) (eps2 := eps2) (eps3 := eps3)
        hn hu hw hsr_ge hsr_sq ht_def hd2_def hd2_pos hX_def
        hphi_lo hphi_hi hsh_def hs1_phi hs2_phi hs3_phi hs1_hi hs3_lo hs3_lt_s2 hs2_lt_s1
        hg1_phi hg3_phi hg3_lt_g2 hg3_lt_g1 hGam1_def hGam2_def hGam3_def
        (by rw [← hJ1_def]; exact hJ1_ge) (by rw [← hJ2_def]; exact hJ2_ge)
        (by rw [← hJ3_def]; exact hJ3_ge)
        (by rw [← hJ1_def]; exact hB1_T) (by rw [← hJ3_def]; exact hB3_T)
        (by rw [← hJ1_def]; exact hB1_Q) (by rw [← hJ2_def]; exact hB2_Q)
        (by rw [← hJ3_def]; exact hB3_Q)
        (by linarith only [heps1_def]) (by linarith only [heps2_def])
        (by linarith only [heps3_def]) heps1_lo heps2_lo heps3_lo
        hz1_def hz2_def hz3_def (by rw [← hN_def]; exact hN1)
        hE_def hE_pos hE1 (by rw [← hN_def]; exact hN_eq) (by rw [← hN_def]; exact hA3)
        hE_lb_exact hE_ub_exact hQE_pos hQE_neg

/-- **Unconditional upper bound for all `n ≥ 33` (`theorem_A_upper_bound_ge_33`):**
Combining `theorem_A_ge_33`, `lemma_P_sum_B`, `lemma_C_coupling`, and `reduction_R`,
EVERY nonzero real plane cuts at most `F(n) = ⌊(9n² + 4n - 17)/4⌋` open unit cubes
of `[0, n]³` for all `n ≥ 33`. -/
theorem theorem_A_upper_bound_ge_33 (n : ℕ) (hn : 33 ≤ n) :
    ∀ a b c t : ℝ, IsNormal a b c → cutCount n a b c t ≤ F n := by
  apply reduction_R n (by omega)
  intro u w t hu hw hcone
  have hx1_pos : 0 < x1 u w := by
    have hr_lt : rad n < 0.0872 := by
      have hsq : (rad n) ^ 2 < (0.0872 : ℝ) ^ 2 := by
        rw [rad_sq, div_lt_iff₀ (by positivity)]
        have hn_r : (33 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith only [hn_r]
      nlinarith only [hsq, rad_pos n]
    unfold x1; linarith only [hu, hw, hcone, hr_lt]
  rcases theorem_A_ge_33 n hn u w hu hw hcone with hB | ⟨hev, hK⟩
  · exact le_trans hB (lemma_P_sum_B (by omega) hx1_pos hu.le hw.le t)
  · rcases hev with ⟨m, hm⟩
    have hc_eq : n = 2 * ((n - 4) / 2) + 4 := by omega
    have hc1 : 1 ≤ (n - 4) / 2 := by omega
    have hne : (u, w) ≠ (0, 0) := fun h => by simp only [Prod.mk.injEq] at h; linarith only [hu, h.1]
    have hC := lemma_C_coupling ((n - 4) / 2) hc1 u w t hu.le hw.le hne hK
    rwa [← hc_eq] at hC

end

end CheeseCutM
