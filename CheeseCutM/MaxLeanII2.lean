/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CheeseCutM.MaxLeanAlg

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Case II-2 Numeric Bounds for Unconditional Theorem A (`n ≥ 33`, `E < 1`)

Closed-form real-algebraic numeric bounds closing the three `(S2)` branches of Case II-2
(`num_II2_S12`, `num_II2_S23p`, `num_II2_S23m`) uniformly for all `n ≥ 33` (`sr = √n ≥ 5.7445`).
-/

@[expose] public section

namespace CheeseCutM

noncomputable section

/-- Case II-2, Pair 1+2 (`S2_12`): proves `> 1` for all `n ≥ 33`. -/
lemma num_II2_S12 {sr t sh E : ℝ} (hsr : 5.7445 ≤ sr) (ht0 : 0 < t)
    (hsh_lo : 1 ≤ sh) (hsh_hi : sh ≤ 4 / 3)
    (hE0 : 0 < E) (hE1 : E < 1) (hE_lb : 3.067 * sh * t ^ 2 ≤ E)
    (hE_ub : E ≤ 3.751 * sh * t ^ 2) :
    1 < 2 * (sr ^ 2 - 3) + 2.777 * sh * t ^ 2 * sr ^ 2 +
      (-2 - 5.3 * t * sr) * E - 7 - 4 * 0.7334 * (sr / t) * E := by
  have hsr_pos : 0 < sr := by linarith only [hsr]
  let s : ℝ := Real.sqrt sh * t
  have hsh_pos : 0 < sh := by linarith only [hsh_lo]
  have hsqsh : (Real.sqrt sh) ^ 2 = sh := Real.sq_sqrt hsh_pos.le
  have hsqrt_lo : 1 ≤ Real.sqrt sh := by
    have hsq : (1 : ℝ) ^ 2 ≤ (Real.sqrt sh) ^ 2 := by rw [hsqsh]; linarith only [hsh_lo]
    nlinarith only [hsq, Real.sqrt_nonneg sh]
  have hsqrt_hi : Real.sqrt sh ≤ 1.15471 := by
    have hsq : (Real.sqrt sh) ^ 2 ≤ 1.15471 ^ 2 := by rw [hsqsh]; linarith only [hsh_hi]
    nlinarith only [hsq, Real.sqrt_nonneg sh]
  have hs_pos : 0 < s := mul_pos (Real.sqrt_pos.2 hsh_pos) ht0
  have hs_sq : s ^ 2 = sh * t ^ 2 := by dsimp [s]; rw [mul_pow, hsqsh]
  have ht_le_s : t ≤ s := by dsimp [s]; nlinarith only [hsqrt_lo, ht0]
  have hs_le_max : s ≤ 0.5712 := by
    have hsq : s ^ 2 ≤ 0.5712 ^ 2 := by rw [hs_sq]; linarith only [hE_lb, hE1]
    nlinarith only [hsq, hs_pos]
  have hinv_t : 1 / t ≤ 1.1548 / s := by
    rw [div_le_div_iff₀ ht0 hs_pos]; dsimp [s]; nlinarith only [hsqrt_hi, ht0]
  by_cases hs1 : s ≤ 0.35
  · have hE_s : E ≤ 3.751 * s ^ 2 := by rw [hs_sq]; linarith only [hE_ub]
    have hZ : 4 * 0.7334 * (sr / t) * E ≤ 12.707 * s * sr := by
      have h1 : (sr / t) * E ≤ (sr / t) * (3.751 * sh * t ^ 2) :=
        mul_le_mul_of_nonneg_left hE_ub (div_nonneg hsr_pos.le ht0.le)
      have h2 : (sr / t) * (3.751 * sh * t ^ 2) = 3.751 * (Real.sqrt sh) * s * sr := by
        have hmul : (Real.sqrt sh) ^ 2 = sh := hsqsh
        calc (sr / t) * (3.751 * sh * t ^ 2)
            = 3.751 * sh * t * sr := by field_simp [ne_of_gt ht0]
          _ = 3.751 * (Real.sqrt sh) ^ 2 * t * sr := by rw [hmul]
          _ = 3.751 * (Real.sqrt sh) * s * sr := by dsimp [s]; ring
      have hss : 0 ≤ s * sr := mul_nonneg hs_pos.le hsr_pos.le
      nlinarith only [h1, h2, hsqrt_hi, hss]
    have hE_lin : -5.3 * t * sr * E ≥ -(19.881 * s ^ 3) * sr := by
      have h1 : t * E ≤ s * (3.751 * s ^ 2) := mul_le_mul ht_le_s hE_s hE0.le hs_pos.le
      have h1sr := mul_le_mul_of_nonneg_right h1 hsr_pos.le
      have hs3_nn : 0 ≤ s ^ 3 * sr := mul_nonneg (pow_nonneg hs_pos.le 3) hsr_pos.le
      linarith only [h1sr, hs3_nn]
    have h0 := quad_sr_gt_one hsr (A := 2) (B := 19.881 * 0.35 ^ 3 + 12.707 * 0.35)
      (C := 13 + 7.502 * 0.35 ^ 2) (by norm_num) (by norm_num) (by norm_num)
    have hs3 : s ^ 3 ≤ 0.35 ^ 3 := by nlinarith only [hs_pos, hs1, sq_nonneg s]
    have hs2 : s ^ 2 ≤ 0.35 ^ 2 := by nlinarith only [hs_pos, hs1]
    have hs3_sr := mul_le_mul_of_nonneg_right hs3 hsr_pos.le
    have hs1_sr := mul_le_mul_of_nonneg_right hs1 hsr_pos.le
    have hq_nn : 0 ≤ 2.777 * sh * t ^ 2 * sr ^ 2 := by positivity
    linarith only [h0, hZ, hE_lin, hE_s, hs3_sr, hs1_sr, hs2, hq_nn]
  · push Not at hs1
    by_cases hs2 : s ≤ 0.5164
    · have hE_s : E ≤ 3.751 * s ^ 2 := by rw [hs_sq]; linarith only [hE_ub]
      have hZ : 4 * 0.7334 * (sr / t) * E ≤ 12.707 * s * sr := by
        have h1 : (sr / t) * E ≤ (sr / t) * (3.751 * sh * t ^ 2) :=
          mul_le_mul_of_nonneg_left hE_ub (div_nonneg hsr_pos.le ht0.le)
        have h2 : (sr / t) * (3.751 * sh * t ^ 2) = 3.751 * (Real.sqrt sh) * s * sr := by
          have hmul : (Real.sqrt sh) ^ 2 = sh := hsqsh
          calc (sr / t) * (3.751 * sh * t ^ 2)
              = 3.751 * sh * t * sr := by field_simp [ne_of_gt ht0]
            _ = 3.751 * (Real.sqrt sh) ^ 2 * t * sr := by rw [hmul]
            _ = 3.751 * (Real.sqrt sh) * s * sr := by dsimp [s]; ring
        have hss : 0 ≤ s * sr := mul_nonneg hs_pos.le hsr_pos.le
        nlinarith only [h1, h2, hsqrt_hi, hss]
      have hE_lin : -5.3 * t * sr * E ≥ -(19.881 * s ^ 3) * sr := by
        have h1 : t * E ≤ s * (3.751 * s ^ 2) := mul_le_mul ht_le_s hE_s hE0.le hs_pos.le
        have h1sr := mul_le_mul_of_nonneg_right h1 hsr_pos.le
        have hs3_nn : 0 ≤ s ^ 3 * sr := mul_nonneg (pow_nonneg hs_pos.le 3) hsr_pos.le
        linarith only [h1sr, hs3_nn]
      have h0 := quad_sr_gt_one hsr (A := 2 + 2.777 * 0.35 ^ 2)
        (B := 19.881 * 0.5164 ^ 3 + 12.707 * 0.5164) (C := 13 + 7.502 * 0.5164 ^ 2)
        (by norm_num) (by norm_num) (by norm_num)
      have hs3 : s ^ 3 ≤ 0.5164 ^ 3 := by nlinarith only [hs_pos, hs2, sq_nonneg s]
      have hs2_hi : s ^ 2 ≤ 0.5164 ^ 2 := by nlinarith only [hs_pos, hs2]
      have hs2_lo : 0.35 ^ 2 ≤ sh * t ^ 2 := by rw [← hs_sq]; nlinarith only [hs1]
      have hs3_sr := mul_le_mul_of_nonneg_right hs3 hsr_pos.le
      have hs2_sr := mul_le_mul_of_nonneg_right hs2 hsr_pos.le
      have hq_lo := mul_le_mul_of_nonneg_right hs2_lo (sq_nonneg sr)
      linarith only [h0, hZ, hE_lin, hE_s, hs3_sr, hs2_sr, hs2_hi, hq_lo]
    · push Not at hs2
      have hZ : 4 * 0.7334 * (sr / t) * E ≤ (4 * 0.7334 * 1.1548 / 0.5164) * sr := by
        have h1 : sr / t = (1 / t) * sr := by ring
        have h2 : 1 / t ≤ 1.1548 / 0.5164 :=
          le_trans hinv_t (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs2.le)
        have h3 : (sr / t) * E ≤ (sr / t) * 1 :=
          mul_le_mul_of_nonneg_left hE1.le (div_nonneg hsr_pos.le ht0.le)
        have h4 := mul_le_mul_of_nonneg_right h2 hsr_pos.le
        linarith only [h1, h3, h4]
      have h0 := quad_sr_gt_one hsr (A := 2 + 2.777 * 0.5164 ^ 2)
        (B := 5.3 * 0.5712 + 4 * 0.7334 * 1.1548 / 0.5164) (C := 15)
        (by norm_num) (by norm_num) (by norm_num)
      have hs2_lo : 0.5164 ^ 2 ≤ sh * t ^ 2 := by rw [← hs_sq]; nlinarith only [hs2]
      have hq_lo := mul_le_mul_of_nonneg_right hs2_lo (sq_nonneg sr)
      have ht_le_max : t ≤ 0.5712 := le_trans ht_le_s hs_le_max
      have htsr_E : t * sr * E ≤ 0.5712 * sr := by
        have h1 : t * sr ≤ 0.5712 * sr := mul_le_mul_of_nonneg_right ht_le_max hsr_pos.le
        have h2 : (t * sr) * E ≤ (t * sr) * 1 := mul_le_mul_of_nonneg_left hE1.le (mul_nonneg ht0.le hsr_pos.le)
        linarith only [h1, h2]
      linarith only [h0, hZ, hq_lo, htsr_E, hE1]

/-- Helper for `num_II2_S23p` Regime A endpoint (`sh = 1` and `sh = 4/3`). -/
private lemma num_II2_S23p_regA_ep {sr t qA c2 b3 b1 ta tb : ℝ}
    (hsr : 5.7445 ≤ sr) (hta : 0 ≤ ta) (hlo : ta ≤ t) (hhi : t ≤ tb)
    (hqA : 0 ≤ qA) (hc2 : 0 ≤ c2) (hb3 : 0 ≤ b3) (hb1 : 0 ≤ b1)
    (hsl : b3 * tb ^ 3 + b1 * tb ≤ 2 * (2 + qA * ta ^ 2) * 5.7445)
    (hval : 1 < (2 + qA * ta ^ 2) * 5.7445 ^ 2 - (b3 * tb ^ 3 + b1 * tb) * 5.7445 - (13 + c2 * tb ^ 2)) :
    1 < 2 * sr ^ 2 - 13 + qA * t ^ 2 * sr ^ 2 - c2 * t ^ 2 - (b3 * t ^ 3 + b1 * t) * sr := by
  have ht0 : 0 ≤ t := le_trans hta hlo
  have hsr_pos : 0 < sr := by linarith only [hsr]
  have h1 : ta ^ 2 ≤ t ^ 2 := by nlinarith only [hta, hlo]
  have h2 : t ^ 2 ≤ tb ^ 2 := by nlinarith only [ht0, hhi]
  have h3 : t ^ 3 ≤ tb ^ 3 := by nlinarith only [ht0, hhi, h2]
  have h0 := quad_sr_gt_one hsr (A := 2 + qA * ta ^ 2) (B := b3 * tb ^ 3 + b1 * tb)
    (C := 13 + c2 * tb ^ 2) (by positivity) hsl hval
  have hq_lo : qA * ta ^ 2 * sr ^ 2 ≤ qA * t ^ 2 * sr ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hqA) (sq_nonneg sr)
  have hc2_hi : c2 * t ^ 2 ≤ c2 * tb ^ 2 := mul_le_mul_of_nonneg_left h2 hc2
  have hb_hi : (b3 * t ^ 3 + b1 * t) * sr ≤ (b3 * tb ^ 3 + b1 * tb) * sr :=
    mul_le_mul_of_nonneg_right (by nlinarith only [hb3, hb1, h3, hhi]) hsr_pos.le
  linarith only [h0, hq_lo, hc2_hi, hb_hi]

/-- Case II-2, Pair 2+3, `φ ≥ 0` (`S2_23p`): proves `> 1` for all `n ≥ 33`. -/
lemma num_II2_S23p {sr t sh E : ℝ} (hsr : 5.7445 ≤ sr) (ht0 : 0 < t)
    (hsh_lo : 1 ≤ sh) (hsh_hi : sh ≤ 4 / 3)
    (hE1 : E < 1) (hE_lb : 3.067 * sh * t ^ 2 ≤ E)
    (hE_ub : E ≤ 3.751 * sh * t ^ 2) :
    1 < 2 * (sr ^ 2 - 3) + 3.375 * sh * t ^ 2 * sr ^ 2 +
      (-2 - 10.668 * t * sr) * E - 4.5 * t * sr - 7 - 4 * 0.7001 * (sr / t) * E := by
  have hsr_pos : 0 < sr := by linarith only [hsr]
  have ht_max : t ≤ 0.5712 := by
    have h1 : 3.067 * t ^ 2 ≤ 1 := by nlinarith only [hE_lb, hE1, hsh_lo, sq_nonneg t]
    have hsq : t ^ 2 ≤ 0.5712 ^ 2 := by linarith only [h1]
    nlinarith only [hsq, ht0]
  have hRegB : ∀ t' : ℝ, 0.447 ≤ t' → t' ≤ 0.5712 →
      1 < 2 * sr ^ 2 - 15 + 3.375 * max (1 / 3.751) (t' ^ 2) * sr ^ 2 -
        (15.168 * t' + 2.8004 / t') * sr := by
    intro t' hlo hhi
    by_cases ht1 : t' ≤ 0.517
    · have hmax : 1 / 3.751 ≤ max (1 / 3.751) (t' ^ 2) := le_max_left _ _
      have hc := convex_t_inv_le (ta := 0.447) (tb := 0.517) (t := t') (B1 := 15.168)
        (Bm1 := 2.8004) (M := 13.260) (by norm_num) hlo ht1 (by norm_num) (by norm_num) (by norm_num)
      have h0 := quad_sr_gt_one hsr (A := 2 + 3.375 / 3.751) (B := 13.260) (C := 15)
        (by norm_num) (by norm_num) (by norm_num)
      have hcs := mul_le_mul_of_nonneg_right hc hsr_pos.le
      have hq := mul_le_mul_of_nonneg_right hmax (sq_nonneg sr)
      linarith only [h0, hcs, hq]
    · push Not at ht1
      have hmax : t' ^ 2 ≤ max (1 / 3.751) (t' ^ 2) := le_max_right _ _
      have h0 := quad_ge_ts_mono hsr (ts := 0.517) (t := t') (A0 := 2) (q := 3.375)
        (B1 := 15.168) (B0 := 0) (Bm1 := 2.8004) (C := 15)
        (by norm_num) ht1.le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have hq := mul_le_mul_of_nonneg_right hmax (sq_nonneg sr)
      linarith only [h0, hq]
  by_cases hEcut : 1 ≤ 3.751 * sh * t ^ 2
  · have ht_lo : 0.447 ≤ t := by
      have h1 : 1 ≤ 3.751 * (4 / 3) * t ^ 2 := by nlinarith only [hEcut, hsh_hi, sq_nonneg t]
      have hsq : 0.447 ^ 2 ≤ t ^ 2 := by linarith only [h1]
      nlinarith only [hsq, ht0]
    have hmax_le : max (1 / 3.751) (t ^ 2) ≤ sh * t ^ 2 := by
      apply max_le
      · linarith only [hEcut]
      · nlinarith only [hsh_lo, sq_nonneg t]
    have h1 := hRegB t ht_lo ht_max
    have h2 : (-2 - 10.668 * t * sr - 4 * 0.7001 * (sr / t)) * 1 ≤
        (-2 - 10.668 * t * sr - 4 * 0.7001 * (sr / t)) * E := by
      have hneg : -2 - 10.668 * t * sr - 4 * 0.7001 * (sr / t) ≤ 0 := by
        have hst : 0 ≤ sr / t := div_nonneg hsr_pos.le ht0.le
        have hts : 0 ≤ t * sr := mul_nonneg ht0.le hsr_pos.le
        linarith only [hst, hts]
      exact mul_le_mul_of_nonpos_left hE1.le hneg
    have hrw : (15.168 * t + 2.8004 / t) * sr =
        10.668 * t * sr + 4.5 * t * sr + 4 * 0.7001 * (sr / t) := by ring
    have hq := mul_le_mul_of_nonneg_right hmax_le (sq_nonneg sr)
    linarith only [h1, h2, hrw, hq]
  · push Not at hEcut
    have hsub : 2 * sr ^ 2 - 13 - 4.5 * t * sr +
        (3.375 * t ^ 2 * sr ^ 2 - 7.502 * t ^ 2 -
          (40.015668 * t ^ 3 + 10.5043004 * t) * sr) * sh ≤
        2 * (sr ^ 2 - 3) + 3.375 * sh * t ^ 2 * sr ^ 2 +
          (-2 - 10.668 * t * sr) * E - 4.5 * t * sr - 7 - 4 * 0.7001 * (sr / t) * E := by
      have hneg : -2 - 10.668 * t * sr - 4 * 0.7001 * (sr / t) ≤ 0 := by
        have hst : 0 ≤ sr / t := div_nonneg hsr_pos.le ht0.le
        have hts : 0 ≤ t * sr := mul_nonneg ht0.le hsr_pos.le
        linarith only [hst, hts]
      have hE_mul := mul_le_mul_of_nonpos_left hE_ub hneg
      have hsimp : (-2 - 10.668 * t * sr - 4 * 0.7001 * (sr / t)) * (3.751 * sh * t ^ 2) =
          (-7.502 * t ^ 2 - (40.015668 * t ^ 3 + 10.5043004 * t) * sr) * sh := by
        field_simp [ne_of_gt ht0]; ring
      linarith only [hE_mul, hsimp]
    have ht_le517 : t ≤ 0.517 := by
      have h1 : 3.751 * t ^ 2 ≤ 1 := by nlinarith only [hEcut, hsh_lo, sq_nonneg t]
      have hsq : t ^ 2 ≤ 0.517 ^ 2 := by linarith only [h1]
      nlinarith only [hsq, ht0]
    have hsh1_ok : 1 < 2 * sr ^ 2 - 13 - 4.5 * t * sr +
        (3.375 * t ^ 2 * sr ^ 2 - 7.502 * t ^ 2 -
          (40.015668 * t ^ 3 + 10.5043004 * t) * sr) * 1 := by
      suffices h : 1 < 2 * sr ^ 2 - 13 + 3.375 * t ^ 2 * sr ^ 2 - 7.502 * t ^ 2 -
          (40.016 * t ^ 3 + 15.005 * t) * sr by
        have ht3sr : 0 ≤ t ^ 3 * sr := mul_nonneg (pow_nonneg ht0.le 3) hsr_pos.le
        have htsr : 0 ≤ t * sr := mul_nonneg ht0.le hsr_pos.le
        linarith only [h, ht3sr, htsr]
      by_cases c1 : t ≤ 0.25
      · exact num_II2_S23p_regA_ep hsr (ta := 0) (tb := 0.25) (by norm_num) ht0.le c1
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · push Not at c1
        by_cases c2 : t ≤ 0.36
        · exact num_II2_S23p_regA_ep hsr (ta := 0.25) (tb := 0.36) (by norm_num) c1.le c2
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · push Not at c2
          by_cases c3 : t ≤ 0.43
          · exact num_II2_S23p_regA_ep hsr (ta := 0.36) (tb := 0.43) (by norm_num) c2.le c3
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · push Not at c3
            by_cases c4 : t ≤ 0.48
            · exact num_II2_S23p_regA_ep hsr (ta := 0.43) (tb := 0.48) (by norm_num) c3.le c4
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            · push Not at c4
              by_cases c5 : t ≤ 0.50
              · exact num_II2_S23p_regA_ep hsr (ta := 0.48) (tb := 0.50) (by norm_num) c4.le c5
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              · push Not at c5
                exact num_II2_S23p_regA_ep hsr (ta := 0.50) (tb := 0.517) (by norm_num) c5.le ht_le517
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    by_cases ht_cut : t ≤ 0.4472
    · have hsh43_ok : 1 < 2 * sr ^ 2 - 13 - 4.5 * t * sr +
          (3.375 * t ^ 2 * sr ^ 2 - 7.502 * t ^ 2 -
            (40.015668 * t ^ 3 + 10.5043004 * t) * sr) * (4 / 3) := by
        suffices h : 1 < 2 * sr ^ 2 - 13 + 4.5 * t ^ 2 * sr ^ 2 - 10.003 * t ^ 2 -
            (53.355 * t ^ 3 + 18.507 * t) * sr by
          have ht3sr : 0 ≤ t ^ 3 * sr := mul_nonneg (pow_nonneg ht0.le 3) hsr_pos.le
          have htsr : 0 ≤ t * sr := mul_nonneg ht0.le hsr_pos.le
          linarith only [h, sq_nonneg t, ht3sr, htsr]
        by_cases c1 : t ≤ 0.22
        · exact num_II2_S23p_regA_ep hsr (ta := 0) (tb := 0.22) (by norm_num) ht0.le c1
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · push Not at c1
          by_cases c2 : t ≤ 0.31
          · exact num_II2_S23p_regA_ep hsr (ta := 0.22) (tb := 0.31) (by norm_num) c1.le c2
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · push Not at c2
            by_cases c3 : t ≤ 0.37
            · exact num_II2_S23p_regA_ep hsr (ta := 0.31) (tb := 0.37) (by norm_num) c2.le c3
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            · push Not at c3
              by_cases c4 : t ≤ 0.415
              · exact num_II2_S23p_regA_ep hsr (ta := 0.37) (tb := 0.415) (by norm_num) c3.le c4
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              · push Not at c4
                exact num_II2_S23p_regA_ep hsr (ta := 0.415) (tb := 0.448) (by norm_num) c4.le
                  (by linarith only [ht_cut])
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact lt_of_lt_of_le (linear_on_interval_ge hsh_lo hsh_hi hsh1_ok hsh43_ok) hsub
    · push Not at ht_cut
      let sh_top : ℝ := 1 / (3.751 * t ^ 2)
      have hsh_le_top : sh ≤ sh_top := by
        dsimp [sh_top]; rw [le_div_iff₀ (by positivity)]; linarith only [hEcut]
      have htop_ok : 1 < 2 * sr ^ 2 - 13 - 4.5 * t * sr +
          (3.375 * t ^ 2 * sr ^ 2 - 7.502 * t ^ 2 -
            (40.015668 * t ^ 3 + 10.5043004 * t) * sr) * sh_top := by
        have heq : 2 * sr ^ 2 - 13 - 4.5 * t * sr +
            (3.375 * t ^ 2 * sr ^ 2 - 7.502 * t ^ 2 -
              (40.015668 * t ^ 3 + 10.5043004 * t) * sr) * sh_top =
            2 * sr ^ 2 - 15 + 3.375 * (1 / 3.751) * sr ^ 2 -
              (15.168 * t + 2.8004 / t) * sr := by
          dsimp [sh_top]; field_simp [ne_of_gt ht0]; ring
        rw [heq]
        have hc := convex_t_inv_le (ta := 0.447) (tb := 0.517) (t := t) (B1 := 15.168)
          (Bm1 := 2.8004) (M := 13.260) (by norm_num) (by linarith only [ht_cut]) ht_le517
          (by norm_num) (by norm_num) (by norm_num)
        have h0 := quad_sr_gt_one hsr (A := 2 + 3.375 / 3.751) (B := 13.260) (C := 15)
          (by norm_num) (by norm_num) (by norm_num)
        have hcs := mul_le_mul_of_nonneg_right hc hsr_pos.le
        linarith only [h0, hcs]
      exact lt_of_lt_of_le (linear_on_interval_ge hsh_lo hsh_le_top hsh1_ok htop_ok) hsub

/-- Case II-2, Pair 2+3, `φ < 0` (`S2_23m`): proves `> 1` for all `n ≥ 33`. -/
lemma num_II2_S23m {sr t sh E : ℝ} (hsr : 5.7445 ≤ sr) (ht0 : 0 < t)
    (hsh_lo : 1 ≤ sh) (hsh_hi : sh ≤ 4 / 3)
    (hE0 : 0 < E) (hE1 : E < 1) (hE_lb : 3.067 * sh * t ^ 2 ≤ E)
    (hE_ub : E ≤ 3.405 * sh * t ^ 2) :
    1 < 2 * (sr ^ 2 - 3) + 2.777 * sh * t ^ 2 * sr ^ 2 +
      (-2 - 5.001 * t * sr) * E - 6 * t * sr - 7 - (8 / 3) * (sr / t) * E := by
  have hsr_pos : 0 < sr := by linarith only [hsr]
  let s : ℝ := Real.sqrt sh * t
  have hsh_pos : 0 < sh := by linarith only [hsh_lo]
  have hsqsh : (Real.sqrt sh) ^ 2 = sh := Real.sq_sqrt hsh_pos.le
  have hsqrt_lo : 1 ≤ Real.sqrt sh := by
    have hsq : (1 : ℝ) ^ 2 ≤ (Real.sqrt sh) ^ 2 := by rw [hsqsh]; linarith only [hsh_lo]
    nlinarith only [hsq, Real.sqrt_nonneg sh]
  have hsqrt_hi : Real.sqrt sh ≤ 1.1548 := by
    have hsq : (Real.sqrt sh) ^ 2 ≤ 1.1548 ^ 2 := by rw [hsqsh]; linarith only [hsh_hi]
    nlinarith only [hsq, Real.sqrt_nonneg sh]
  have hs_pos : 0 < s := mul_pos (Real.sqrt_pos.2 hsh_pos) ht0
  have hs_sq : s ^ 2 = sh * t ^ 2 := by dsimp [s]; rw [mul_pow, hsqsh]
  have ht_le_s : t ≤ s := by dsimp [s]; nlinarith only [hsqrt_lo, ht0]
  have hs_le_max : s ≤ 0.5712 := by
    have hsq : s ^ 2 ≤ 0.5712 ^ 2 := by rw [hs_sq]; linarith only [hE_lb, hE1]
    nlinarith only [hsq, hs_pos]
  have hinv_t : 1 / t ≤ 1.1548 / s := by
    rw [div_le_div_iff₀ ht0 hs_pos]; dsimp [s]; nlinarith only [hsqrt_hi, ht0]
  have hE_s : E ≤ 3.405 * s ^ 2 := by rw [hs_sq]; linarith only [hE_ub]
  have hZ_s : (8 / 3) * (sr / t) * E ≤ (8 / 3 * 3.405 * 1.1548) * s * sr := by
    have h1 : (sr / t) * E ≤ (sr / t) * (3.405 * sh * t ^ 2) :=
      mul_le_mul_of_nonneg_left hE_ub (div_nonneg hsr_pos.le ht0.le)
    have h2 : (sr / t) * (3.405 * sh * t ^ 2) = 3.405 * (Real.sqrt sh) * s * sr := by
      have hmul : (Real.sqrt sh) ^ 2 = sh := hsqsh
      calc (sr / t) * (3.405 * sh * t ^ 2)
          = 3.405 * sh * t * sr := by field_simp [ne_of_gt ht0]
        _ = 3.405 * (Real.sqrt sh) ^ 2 * t * sr := by rw [hmul]
        _ = 3.405 * (Real.sqrt sh) * s * sr := by dsimp [s]; ring
    have hss : 0 ≤ s * sr := mul_nonneg hs_pos.le hsr_pos.le
    nlinarith only [h1, h2, hsqrt_hi, hss]
  have hE_lin : -5.001 * t * sr * E ≥ -(5.001 * 3.405 * s ^ 3) * sr := by
    have h1 : t * E ≤ s * (3.405 * s ^ 2) := mul_le_mul ht_le_s hE_s hE0.le hs_pos.le
    have h1sr := mul_le_mul_of_nonneg_right h1 hsr_pos.le
    linarith only [h1sr]
  have ht_sr : t * sr ≤ s * sr := mul_le_mul_of_nonneg_right ht_le_s hsr_pos.le
  by_cases hs1 : s ≤ 0.30
  · have h0 := quad_sr_gt_one hsr (A := 2)
      (B := 5.001 * 3.405 * 0.30 ^ 3 + (6 + 8 / 3 * 3.405 * 1.1548) * 0.30)
      (C := 13 + 6.81 * 0.30 ^ 2) (by norm_num) (by norm_num) (by norm_num)
    have hs3 : s ^ 3 ≤ 0.30 ^ 3 := by nlinarith only [hs_pos, hs1, sq_nonneg s]
    have hs2 : s ^ 2 ≤ 0.30 ^ 2 := by nlinarith only [hs_pos, hs1]
    have hs3_sr := mul_le_mul_of_nonneg_right hs3 hsr_pos.le
    have hs1_sr := mul_le_mul_of_nonneg_right hs1 hsr_pos.le
    have hq_nn : 0 ≤ 2.777 * sh * t ^ 2 * sr ^ 2 := by positivity
    linarith only [h0, hZ_s, hE_lin, hE_s, ht_sr, hs3_sr, hs1_sr, hs2, hq_nn]
  · push Not at hs1
    by_cases hs2 : s ≤ 0.45
    · have h0 := quad_sr_gt_one hsr (A := 2 + 2.777 * 0.30 ^ 2)
        (B := 5.001 * 3.405 * 0.45 ^ 3 + (6 + 8 / 3 * 3.405 * 1.1548) * 0.45)
        (C := 13 + 6.81 * 0.45 ^ 2) (by norm_num) (by norm_num) (by norm_num)
      have hs3 : s ^ 3 ≤ 0.45 ^ 3 := by nlinarith only [hs_pos, hs2, sq_nonneg s]
      have hs2_hi : s ^ 2 ≤ 0.45 ^ 2 := by nlinarith only [hs_pos, hs2]
      have hs2_lo : 0.30 ^ 2 ≤ sh * t ^ 2 := by rw [← hs_sq]; nlinarith only [hs1]
      have hs3_sr := mul_le_mul_of_nonneg_right hs3 hsr_pos.le
      have hs2_sr := mul_le_mul_of_nonneg_right hs2 hsr_pos.le
      have hq_lo := mul_le_mul_of_nonneg_right hs2_lo (sq_nonneg sr)
      linarith only [h0, hZ_s, hE_lin, hE_s, ht_sr, hs3_sr, hs2_sr, hs2_hi, hq_lo]
    · push Not at hs2
      by_cases hs3 : s ≤ 0.542
      · have h0 := quad_sr_gt_one hsr (A := 2 + 2.777 * 0.45 ^ 2)
          (B := 5.001 * 3.405 * 0.542 ^ 3 + (6 + 8 / 3 * 3.405 * 1.1548) * 0.542)
          (C := 13 + 6.81 * 0.542 ^ 2) (by norm_num) (by norm_num) (by norm_num)
        have hs3_hi : s ^ 3 ≤ 0.542 ^ 3 := by nlinarith only [hs_pos, hs3, sq_nonneg s]
        have hs2_hi : s ^ 2 ≤ 0.542 ^ 2 := by nlinarith only [hs_pos, hs3]
        have hs2_lo : 0.45 ^ 2 ≤ sh * t ^ 2 := by rw [← hs_sq]; nlinarith only [hs2]
        have hs3_sr := mul_le_mul_of_nonneg_right hs3_hi hsr_pos.le
        have hs2_sr := mul_le_mul_of_nonneg_right hs3 hsr_pos.le
        have hq_lo := mul_le_mul_of_nonneg_right hs2_lo (sq_nonneg sr)
        linarith only [h0, hZ_s, hE_lin, hE_s, ht_sr, hs3_sr, hs2_sr, hs2_hi, hq_lo]
      · push Not at hs3
        have hZ : (8 / 3) * (sr / t) * E ≤ (8 / 3 * 1.1548 / 0.542) * sr := by
          have h1 : sr / t = (1 / t) * sr := by ring
          have h2 : 1 / t ≤ 1.1548 / 0.542 :=
            le_trans hinv_t (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs3.le)
          have h3 : (sr / t) * E ≤ (sr / t) * 1 :=
            mul_le_mul_of_nonneg_left hE1.le (div_nonneg hsr_pos.le ht0.le)
          have h4 := mul_le_mul_of_nonneg_right h2 hsr_pos.le
          linarith only [h1, h3, h4]
        have h0 := quad_sr_gt_one hsr (A := 2 + 2.777 * 0.542 ^ 2)
          (B := 11.001 * 0.5712 + 8 / 3 * 1.1548 / 0.542) (C := 15)
          (by norm_num) (by norm_num) (by norm_num)
        have hs2_lo : 0.542 ^ 2 ≤ sh * t ^ 2 := by rw [← hs_sq]; nlinarith only [hs3]
        have hq_lo := mul_le_mul_of_nonneg_right hs2_lo (sq_nonneg sr)
        have ht_le_max : t ≤ 0.5712 := le_trans ht_le_s hs_le_max
        have htsr_max : t * sr ≤ 0.5712 * sr := mul_le_mul_of_nonneg_right ht_le_max hsr_pos.le
        have htsr_E : t * sr * E ≤ 0.5712 * sr := by
          have h1 : (t * sr) * E ≤ (t * sr) * 1 := mul_le_mul_of_nonneg_left hE1.le (mul_nonneg ht0.le hsr_pos.le)
          linarith only [h1, htsr_max]
        linarith only [h0, hZ, hq_lo, htsr_max, htsr_E, hE1]

end

end CheeseCutM
