/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CheeseCutM.MaxLeanAlg

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Case II-1 Numeric Bounds for Unconditional Theorem A (`n ≥ 33`, `E ≥ 1`)

Closed-form real-algebraic numeric bounds closing the four weighted-average pincer
branches of Case II-1 (`num_II1_1p`, `num_II1_3p`, `num_II1_1m`, `num_II1_3m`)
uniformly for all `n ≥ 33` (`sr = √n ≥ 5.7445`).
-/

@[expose] public section

namespace CheeseCutM

noncomputable section

/-- Case II-1, `φ ≥ 0`, Pair 1 branch (`w = 0.78`): proves `> 1` for all `n ≥ 33`. -/
lemma num_II1_1p {sr t sh : ℝ} (hsr : 5.7445 ≤ sr) (ht0 : 0 < t)
    (hsh_lo : 1 ≤ sh) (hsh_hi : sh ≤ 4 / 3) (hE : 1 ≤ 3.76 * sh * t ^ 2) :
    let n : ℝ := sr ^ 2
    let X : ℝ := t * sr
    let g3 : ℝ := -min (3.452 * X) (2.819 * sr)
    let base : ℝ := 3.375 * sh * X ^ 2 + 2 + 0.583 * X
    let ca : ℝ := 0.44 * n - 4.44 - 3.12 * X - 2.2162 * (sr / t)
    let cb : ℝ := 1.12 * n - 6 + 2 * g3 - 1.76 * X - 0.6635 * (sr / t)
    1 < base + min 0 ca + min 0 (2 * cb) := by
  intro n X g3 base ca cb
  have hsr_pos : 0 < sr := by linarith only [hsr]
  have ht_lo : 0.446 ≤ t := by
    have hsq : 0.446 ^ 2 ≤ t ^ 2 := by nlinarith only [hE, hsh_hi, sq_nonneg t]
    nlinarith only [hsq, ht0]
  have hg3_lin : -3.452 * X ≤ g3 := by dsimp [g3]; linarith only [min_le_left (3.452 * X) (2.819 * sr)]
  have hshX2_E : n / 3.76 ≤ sh * X ^ 2 := by
    have hrw : sh * X ^ 2 = sh * t ^ 2 * sr ^ 2 := by dsimp [X]; ring
    have hmul := mul_le_mul_of_nonneg_right hE (sq_nonneg sr)
    have hmul' : sr ^ 2 ≤ 3.76 * (sh * X ^ 2) := by
      calc sr ^ 2 = 1 * sr ^ 2 := by ring
        _ ≤ 3.76 * sh * t ^ 2 * sr ^ 2 := hmul
        _ = 3.76 * (sh * X ^ 2) := by rw [hrw]; ring
    dsimp [n]; exact (div_le_iff₀ (by norm_num)).2 (by linarith only [hmul'])
  have hshX2_t : t ^ 2 * n ≤ sh * X ^ 2 := by
    have hrw : sh * X ^ 2 = sh * (t ^ 2 * n) := by dsimp [X, n]; ring
    nlinarith only [hrw, hsh_lo, mul_nonneg (sq_nonneg t) (sq_nonneg sr)]
  suffices h4 : 1 < base ∧ 1 < base + ca ∧ 1 < base + 2 * cb ∧ 1 < base + ca + 2 * cb by
    rcases le_total 0 ca with hca | hca <;> rcases le_total 0 (2 * cb) with hcb | hcb
    · rw [min_eq_left hca, min_eq_left hcb]; linarith only [h4.1]
    · rw [min_eq_left hca, min_eq_right hcb]; linarith only [h4.2.2.1]
    · rw [min_eq_right hca, min_eq_left hcb]; linarith only [h4.2.1]
    · rw [min_eq_right hca, min_eq_right hcb]; linarith only [h4.2.2.2]
  by_cases hts : t ≤ 0.516
  · have hqA : (3.375 / 3.76) * sr ^ 2 ≤ 3.375 * sh * X ^ 2 := by
      have hrw : (3.375 / 3.76) * sr ^ 2 = 3.375 * (n / 3.76) := by dsimp [n]; ring
      linarith only [hrw, hshX2_E]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 := quad_sr_gt_one hsr (A := 3.375 / 3.76) (B := -0.583 * 0.446) (C := -2)
        (by norm_num) (by norm_num) (by norm_num)
      have hX_lb : 0.446 * sr ≤ X := by dsimp [X]; nlinarith only [ht_lo, hsr_pos]
      dsimp [base]; linarith only [h1, hqA, hX_lb]
    · have hc := convex_t_inv_le (ta := 0.446) (tb := 0.516) (t := t) (B1 := 2.537)
        (Bm1 := 2.2162) (M := 6.101) (by norm_num) ht_lo hts (by norm_num) (by norm_num) (by norm_num)
      have h1 := quad_sr_gt_one hsr (A := 0.44 + 3.375 / 3.76) (B := 6.101) (C := 2.44)
        (by norm_num) (by norm_num) (by norm_num)
      have hrw : 2.537 * X + 2.2162 * (sr / t) = (2.537 * t + 2.2162 / t) * sr := by dsimp [X]; ring
      have hcs := mul_le_mul_of_nonneg_right hc hsr_pos.le
      dsimp [base, ca, n]; linarith only [h1, hqA, hrw, hcs]
    · have hc := convex_t_inv_le (ta := 0.446) (tb := 0.516) (t := t) (B1 := 16.745)
        (Bm1 := 1.327) (M := 11.213) (by norm_num) ht_lo hts (by norm_num) (by norm_num) (by norm_num)
      have h1 := quad_sr_gt_one hsr (A := 2.24 + 3.375 / 3.76) (B := 11.213) (C := 10)
        (by norm_num) (by norm_num) (by norm_num)
      have hrw : 16.745 * X + 1.327 * (sr / t) = (16.745 * t + 1.327 / t) * sr := by dsimp [X]; ring
      have hcs := mul_le_mul_of_nonneg_right hc hsr_pos.le
      dsimp [base, cb, n]; linarith only [h1, hqA, hg3_lin, hrw, hcs]
    · have hc := convex_t_inv_le (ta := 0.446) (tb := 0.516) (t := t) (B1 := 19.865)
        (Bm1 := 3.5432) (M := 17.118) (by norm_num) ht_lo hts (by norm_num) (by norm_num) (by norm_num)
      have h1 := quad_sr_gt_one hsr (A := 2.68 + 3.375 / 3.76) (B := 17.118) (C := 14.44)
        (by norm_num) (by norm_num) (by norm_num)
      have hrw : 19.865 * X + 3.5432 * (sr / t) = (19.865 * t + 3.5432 / t) * sr := by dsimp [X]; ring
      have hcs := mul_le_mul_of_nonneg_right hc hsr_pos.le
      dsimp [base, ca, cb, n]; linarith only [h1, hqA, hg3_lin, hrw, hcs]
  · push Not at hts
    have hqA : 3.375 * t ^ 2 * sr ^ 2 ≤ 3.375 * sh * X ^ 2 := by dsimp [n] at hshX2_t; linarith only [hshX2_t]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 := quad_ge_ts_mono hsr (ts := 0.516) (t := t) (A0 := 0) (q := 3.375)
        (B1 := -0.583) (B0 := 0) (Bm1 := 0) (C := -2)
        (by norm_num) hts.le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have hrw : (-0.583 * t + 0 + 0 / t) * sr = -0.583 * X := by dsimp [X]; ring
      dsimp [base]; linarith only [h1, hqA, hrw]
    · have h1 := quad_ge_ts_mono hsr (ts := 0.516) (t := t) (A0 := 0.44) (q := 3.375)
        (B1 := 2.537) (B0 := 0) (Bm1 := 2.2162) (C := 2.44)
        (by norm_num) hts.le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have hrw : (2.537 * t + 0 + 2.2162 / t) * sr = 2.537 * X + 2.2162 * (sr / t) := by dsimp [X]; ring
      dsimp [base, ca, n]; linarith only [h1, hqA, hrw]
    · have h1 := quad_ge_ts_mono hsr (ts := 0.516) (t := t) (A0 := 2.24) (q := 3.375)
        (B1 := 16.745) (B0 := 0) (Bm1 := 1.327) (C := 10)
        (by norm_num) hts.le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have hrw : (16.745 * t + 0 + 1.327 / t) * sr = 16.745 * X + 1.327 * (sr / t) := by dsimp [X]; ring
      dsimp [base, cb, n]; linarith only [h1, hqA, hg3_lin, hrw]
    · have h1 := quad_ge_ts_mono hsr (ts := 0.516) (t := t) (A0 := 2.68) (q := 3.375)
        (B1 := 19.865) (B0 := 0) (Bm1 := 3.5432) (C := 14.44)
        (by norm_num) hts.le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have hrw : (19.865 * t + 0 + 3.5432 / t) * sr = 19.865 * X + 3.5432 * (sr / t) := by dsimp [X]; ring
      dsimp [base, ca, cb, n]; linarith only [h1, hqA, hg3_lin, hrw]

/-- Case II-1, `φ ≥ 0`, Pair 3 branch (`w = 0.75`): proves `> 1` for all `n ≥ 33`. -/
lemma num_II1_3p {sr t sh : ℝ} (hsr : 5.7445 ≤ sr) (ht0 : 0 < t)
    (hsh_lo : 1 ≤ sh) (hsh_hi : sh ≤ 4 / 3) (hE : 1 ≤ 3.76 * sh * t ^ 2) :
    let n : ℝ := sr ^ 2
    let X : ℝ := t * sr
    let g3 : ℝ := -min (3.452 * X) (2.819 * sr)
    let base : ℝ := 3.375 * sh * X ^ 2 + 2 + 0.5 * g3
    let ca : ℝ := 0.5 * n - 4.5 - 3 * X - 2.131 * (sr / t)
    let cb : ℝ := n - 6 + 2 * g3 - 0.667 * (sr / t)
    1 < base + min 0 ca + min 0 (2 * cb) := by
  intro n X g3 base ca cb
  have hsr_pos : 0 < sr := by linarith only [hsr]
  have ht_lo : 0.446 ≤ t := by
    have hsq : 0.446 ^ 2 ≤ t ^ 2 := by nlinarith only [hE, hsh_hi, sq_nonneg t]
    nlinarith only [hsq, ht0]
  have hg3_lin : -3.452 * X ≤ g3 := by dsimp [g3]; linarith only [min_le_left (3.452 * X) (2.819 * sr)]
  have hshX2_E : n / 3.76 ≤ sh * X ^ 2 := by
    have hrw : sh * X ^ 2 = sh * t ^ 2 * sr ^ 2 := by dsimp [X]; ring
    have hmul := mul_le_mul_of_nonneg_right hE (sq_nonneg sr)
    have hmul' : sr ^ 2 ≤ 3.76 * (sh * X ^ 2) := by
      calc sr ^ 2 = 1 * sr ^ 2 := by ring
        _ ≤ 3.76 * sh * t ^ 2 * sr ^ 2 := hmul
        _ = 3.76 * (sh * X ^ 2) := by rw [hrw]; ring
    dsimp [n]; exact (div_le_iff₀ (by norm_num)).2 (by linarith only [hmul'])
  have hshX2_t : t ^ 2 * n ≤ sh * X ^ 2 := by
    have hrw : sh * X ^ 2 = sh * (t ^ 2 * n) := by dsimp [X, n]; ring
    nlinarith only [hrw, hsh_lo, mul_nonneg (sq_nonneg t) (sq_nonneg sr)]
  suffices h4 : 1 < base ∧ 1 < base + ca ∧ 1 < base + 2 * cb ∧ 1 < base + ca + 2 * cb by
    rcases le_total 0 ca with hca | hca <;> rcases le_total 0 (2 * cb) with hcb | hcb
    · rw [min_eq_left hca, min_eq_left hcb]; linarith only [h4.1]
    · rw [min_eq_left hca, min_eq_right hcb]; linarith only [h4.2.2.1]
    · rw [min_eq_right hca, min_eq_left hcb]; linarith only [h4.2.1]
    · rw [min_eq_right hca, min_eq_right hcb]; linarith only [h4.2.2.2]
  by_cases hts : t ≤ 0.516
  · have hqA : (3.375 / 3.76) * sr ^ 2 ≤ 3.375 * sh * X ^ 2 := by
      have hrw : (3.375 / 3.76) * sr ^ 2 = 3.375 * (n / 3.76) := by dsimp [n]; ring
      linarith only [hrw, hshX2_E]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 := quad_sr_gt_one hsr (A := 3.375 / 3.76) (B := 1.726 * 0.516) (C := -2)
        (by norm_num) (by norm_num) (by norm_num)
      have hX_ub : X ≤ 0.516 * sr := by dsimp [X]; nlinarith only [hts, hsr_pos]
      dsimp [base]; linarith only [h1, hqA, hg3_lin, hX_ub]
    · have hc := convex_t_inv_le (ta := 0.446) (tb := 0.516) (t := t) (B1 := 4.726)
        (Bm1 := 2.131) (M := 6.886) (by norm_num) ht_lo hts (by norm_num) (by norm_num) (by norm_num)
      have h1 := quad_sr_gt_one hsr (A := 0.5 + 3.375 / 3.76) (B := 6.886) (C := 2.5)
        (by norm_num) (by norm_num) (by norm_num)
      have hrw : 4.726 * X + 2.131 * (sr / t) = (4.726 * t + 2.131 / t) * sr := by dsimp [X]; ring
      have hcs := mul_le_mul_of_nonneg_right hc hsr_pos.le
      dsimp [base, ca, n]; linarith only [h1, hqA, hg3_lin, hrw, hcs]
    · have hc := convex_t_inv_le (ta := 0.446) (tb := 0.516) (t := t) (B1 := 15.534)
        (Bm1 := 1.334) (M := 10.601) (by norm_num) ht_lo hts (by norm_num) (by norm_num) (by norm_num)
      have h1 := quad_sr_gt_one hsr (A := 2 + 3.375 / 3.76) (B := 10.601) (C := 10)
        (by norm_num) (by norm_num) (by norm_num)
      have hrw : 15.534 * X + 1.334 * (sr / t) = (15.534 * t + 1.334 / t) * sr := by dsimp [X]; ring
      have hcs := mul_le_mul_of_nonneg_right hc hsr_pos.le
      dsimp [base, cb, n]; linarith only [h1, hqA, hg3_lin, hrw, hcs]
    · have hc := convex_t_inv_le (ta := 0.446) (tb := 0.516) (t := t) (B1 := 18.534)
        (Bm1 := 3.465) (M := 16.28) (by norm_num) ht_lo hts (by norm_num) (by norm_num) (by norm_num)
      have h1 := quad_sr_gt_one hsr (A := 2.5 + 3.375 / 3.76) (B := 16.28) (C := 14.5)
        (by norm_num) (by norm_num) (by norm_num)
      have hrw : 18.534 * X + 3.465 * (sr / t) = (18.534 * t + 3.465 / t) * sr := by dsimp [X]; ring
      have hcs := mul_le_mul_of_nonneg_right hc hsr_pos.le
      dsimp [base, ca, cb, n]; linarith only [h1, hqA, hg3_lin, hrw, hcs]
  · push Not at hts
    have hqA : 3.375 * t ^ 2 * sr ^ 2 ≤ 3.375 * sh * X ^ 2 := by dsimp [n] at hshX2_t; linarith only [hshX2_t]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 := quad_ge_ts_mono hsr (ts := 0.516) (t := t) (A0 := 0) (q := 3.375)
        (B1 := 1.726) (B0 := 0) (Bm1 := 0) (C := -2)
        (by norm_num) hts.le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have hrw : (1.726 * t + 0 + 0 / t) * sr = 1.726 * X := by dsimp [X]; ring
      dsimp [base]; linarith only [h1, hqA, hg3_lin, hrw]
    · have h1 := quad_ge_ts_mono hsr (ts := 0.516) (t := t) (A0 := 0.5) (q := 3.375)
        (B1 := 4.726) (B0 := 0) (Bm1 := 2.131) (C := 2.5)
        (by norm_num) hts.le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have hrw : (4.726 * t + 0 + 2.131 / t) * sr = 4.726 * X + 2.131 * (sr / t) := by dsimp [X]; ring
      dsimp [base, ca, n]; linarith only [h1, hqA, hg3_lin, hrw]
    · have h1 := quad_ge_ts_mono hsr (ts := 0.516) (t := t) (A0 := 2) (q := 3.375)
        (B1 := 15.534) (B0 := 0) (Bm1 := 1.334) (C := 10)
        (by norm_num) hts.le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have hrw : (15.534 * t + 0 + 1.334 / t) * sr = 15.534 * X + 1.334 * (sr / t) := by dsimp [X]; ring
      dsimp [base, cb, n]; linarith only [h1, hqA, hg3_lin, hrw]
    · have h1 := quad_ge_ts_mono hsr (ts := 0.516) (t := t) (A0 := 2.5) (q := 3.375)
        (B1 := 18.534) (B0 := 0) (Bm1 := 3.465) (C := 14.5)
        (by norm_num) hts.le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have hrw : (18.534 * t + 0 + 3.465 / t) * sr = 18.534 * X + 3.465 * (sr / t) := by dsimp [X]; ring
      dsimp [base, ca, cb, n]; linarith only [h1, hqA, hg3_lin, hrw]

/-- Case II-1, `φ < 0`, Pair 1 branch (`w = 0.78`): proves `> 1` for all `n ≥ 33`. -/
lemma num_II1_1m {sr t sh d2 : ℝ} (hsr : 5.7445 ≤ sr) (ht0 : 0 < t)
    (hsh_lo : 1 ≤ sh) (hsh_hi : sh ≤ 4 / 3)
    (hd2_eq : d2 = t / sr) (hd2_hi : d2 ≤ 0.2616)
    (hE : 1 ≤ (3.375 + 2.915 * d2 ^ 2) * sh * t ^ 2) :
    let n : ℝ := sr ^ 2
    let X : ℝ := t * sr
    let g3 : ℝ := -min (2.589 * X) (2.819 * sr)
    let base : ℝ := (3.375 - 6.75 * d2 + 7.71 * d2 ^ 2) * sh * X ^ 2 + 2 - 1.908 * X
    let ca : ℝ := 0.44 * n - 4.44 - 2.360 * X - 2.080 * (sr / t)
    let cb : ℝ := 1.12 * n - 6 + 2 * g3 - 2.332 * X - 0.7402 * (sr / t)
    1 < base + min 0 ca + min 0 (2 * cb) := by
  intro n X g3 base ca cb
  have hsr_pos : 0 < sr := by linarith only [hsr]
  have hd2_nn : 0 ≤ d2 := by rw [hd2_eq]; positivity
  have hshX2_nn : 0 ≤ sh * X ^ 2 := mul_nonneg (by linarith only [hsh_lo]) (sq_nonneg X)
  have ht_lo : 0.457 ≤ t := by
    have he_ub : 3.375 + 2.915 * d2 ^ 2 ≤ 3.575 := by nlinarith only [hd2_nn, hd2_hi]
    have h1 : 1 ≤ 3.575 * (4 / 3) * t ^ 2 := by
      have hsh_t : 0 ≤ sh * t ^ 2 := mul_nonneg (by linarith only [hsh_lo]) (sq_nonneg t)
      have ha : (3.375 + 2.915 * d2 ^ 2) * (sh * t ^ 2) ≤ 3.575 * (sh * t ^ 2) :=
        mul_le_mul_of_nonneg_right he_ub hsh_t
      have hb : 3.575 * (sh * t ^ 2) ≤ 3.575 * ((4 / 3) * t ^ 2) := by
        nlinarith only [hsh_hi, sq_nonneg t]
      linarith only [hE, ha, hb]
    have hsq : 0.457 ^ 2 ≤ t ^ 2 := by linarith only [h1]
    nlinarith only [hsq, ht0]
  have hg3_lin : -2.589 * X ≤ g3 := by dsimp [g3]; linarith only [min_le_left (2.589 * X) (2.819 * sr)]
  have hg3_cap : -2.819 * sr ≤ g3 := by dsimp [g3]; linarith only [min_le_right (2.589 * X) (2.819 * sr)]
  have hshX2_t : t ^ 2 * sr ^ 2 ≤ sh * X ^ 2 := by
    have hrw : sh * X ^ 2 = sh * (t ^ 2 * sr ^ 2) := by dsimp [X]; ring
    nlinarith only [hrw, hsh_lo, mul_nonneg (sq_nonneg t) (sq_nonneg sr)]
  suffices h4 : 1 < base ∧ 1 < base + ca ∧ 1 < base + 2 * cb ∧ 1 < base + ca + 2 * cb by
    rcases le_total 0 ca with hca | hca <;> rcases le_total 0 (2 * cb) with hcb | hcb
    · rw [min_eq_left hca, min_eq_left hcb]; linarith only [h4.1]
    · rw [min_eq_left hca, min_eq_right hcb]; linarith only [h4.2.2.1]
    · rw [min_eq_right hca, min_eq_left hcb]; linarith only [h4.2.1]
    · rw [min_eq_right hca, min_eq_right hcb]; linarith only [h4.2.2.2]
  by_cases h1 : t ≤ 0.543
  · have hdm : d2 ≤ 0.09453 := by
      rw [hd2_eq, div_le_iff₀ hsr_pos]; nlinarith only [h1, hsr]
    have he1 : 3.375 + 2.915 * d2 ^ 2 ≤ 3.402 := by nlinarith only [hd2_nn, hdm]
    have hq1 : 2.805 ≤ 3.375 - 6.75 * d2 + 7.71 * d2 ^ 2 :=
      le_trans (by norm_num) (q_neg_mono hdm (by norm_num))
    have hshX2_E : sr ^ 2 / 3.402 ≤ sh * X ^ 2 := by
      have hrw : sh * X ^ 2 = sh * t ^ 2 * sr ^ 2 := by dsimp [X]; ring
      have hsh_t : 0 ≤ sh * t ^ 2 := mul_nonneg (by linarith only [hsh_lo]) (sq_nonneg t)
      have h1' : 1 ≤ 3.402 * (sh * t ^ 2) := by
        have ha : (3.375 + 2.915 * d2 ^ 2) * (sh * t ^ 2) ≤ 3.402 * (sh * t ^ 2) :=
          mul_le_mul_of_nonneg_right he1 hsh_t
        linarith only [hE, ha]
      have hmul := mul_le_mul_of_nonneg_right h1' (sq_nonneg sr)
      have hmul' : sr ^ 2 ≤ 3.402 * (sh * X ^ 2) := by
        calc sr ^ 2 = 1 * sr ^ 2 := by ring
          _ ≤ 3.402 * (sh * t ^ 2) * sr ^ 2 := hmul
          _ = 3.402 * (sh * X ^ 2) := by rw [hrw]; ring
      exact (div_le_iff₀ (by norm_num)).2 (by linarith only [hmul'])
    have hqA : (2.805 / 3.402) * sr ^ 2 ≤ (3.375 - 6.75 * d2 + 7.71 * d2 ^ 2) * sh * X ^ 2 := by
      have ha : 2.805 * (sh * X ^ 2) ≤ (3.375 - 6.75 * d2 + 7.71 * d2 ^ 2) * (sh * X ^ 2) :=
        mul_le_mul_of_nonneg_right hq1 hshX2_nn
      have hrw : (3.375 - 6.75 * d2 + 7.71 * d2 ^ 2) * sh * X ^ 2 =
          (3.375 - 6.75 * d2 + 7.71 * d2 ^ 2) * (sh * X ^ 2) := by ring
      have hrw2 : (2.805 / 3.402) * sr ^ 2 = 2.805 * (sr ^ 2 / 3.402) := by ring
      linarith only [ha, hrw, hrw2, hshX2_E]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h0 := quad_sr_gt_one hsr (A := 2.805 / 3.402) (B := 1.908 * 0.543) (C := -2)
        (by norm_num) (by norm_num) (by norm_num)
      have hX_ub : X ≤ 0.543 * sr := by dsimp [X]; nlinarith only [h1, hsr_pos]
      dsimp [base]; linarith only [h0, hqA, hX_ub]
    · have hc := convex_t_inv_le (ta := 0.457) (tb := 0.543) (t := t) (B1 := 4.268)
        (Bm1 := 2.080) (M := 6.503) (by norm_num) ht_lo h1 (by norm_num) (by norm_num) (by norm_num)
      have h0 := quad_sr_gt_one hsr (A := 0.44 + 2.805 / 3.402) (B := 6.503) (C := 2.44)
        (by norm_num) (by norm_num) (by norm_num)
      have hrw : 4.268 * X + 2.080 * (sr / t) = (4.268 * t + 2.080 / t) * sr := by dsimp [X]; ring
      have hcs := mul_le_mul_of_nonneg_right hc hsr_pos.le
      dsimp [base, ca, n]; linarith only [h0, hqA, hrw, hcs]
    · have hc := convex_t_inv_le (ta := 0.457) (tb := 0.543) (t := t) (B1 := 16.928)
        (Bm1 := 1.4804) (M := 11.920) (by norm_num) ht_lo h1 (by norm_num) (by norm_num) (by norm_num)
      have h0 := quad_sr_gt_one hsr (A := 2.24 + 2.805 / 3.402) (B := 11.920) (C := 10)
        (by norm_num) (by norm_num) (by norm_num)
      have hrw : 16.928 * X + 1.4804 * (sr / t) = (16.928 * t + 1.4804 / t) * sr := by dsimp [X]; ring
      have hcs := mul_le_mul_of_nonneg_right hc hsr_pos.le
      dsimp [base, cb, n]; linarith only [h0, hqA, hg3_lin, hrw, hcs]
    · have hc := convex_t_inv_le (ta := 0.457) (tb := 0.543) (t := t) (B1 := 19.288)
        (Bm1 := 3.5604) (M := 17.032) (by norm_num) ht_lo h1 (by norm_num) (by norm_num) (by norm_num)
      have h0 := quad_sr_gt_one hsr (A := 2.68 + 2.805 / 3.402) (B := 17.032) (C := 14.44)
        (by norm_num) (by norm_num) (by norm_num)
      have hrw : 19.288 * X + 3.5604 * (sr / t) = (19.288 * t + 3.5604 / t) * sr := by dsimp [X]; ring
      have hcs := mul_le_mul_of_nonneg_right hc hsr_pos.le
      dsimp [base, ca, cb, n]; linarith only [h0, hqA, hg3_lin, hrw, hcs]
  · push Not at h1
    by_cases h2 : t ≤ 0.65
    · have hdm : d2 ≤ 0.1132 := by rw [hd2_eq, div_le_iff₀ hsr_pos]; nlinarith only [h2, hsr]
      have hq2 : 2.709 ≤ 3.375 - 6.75 * d2 + 7.71 * d2 ^ 2 :=
        le_trans (by norm_num) (q_neg_mono hdm (by norm_num))
      have hqA : 2.709 * t ^ 2 * sr ^ 2 ≤ (3.375 - 6.75 * d2 + 7.71 * d2 ^ 2) * sh * X ^ 2 := by
        have ha := mul_le_mul_of_nonneg_right hq2 hshX2_nn
        linarith only [ha, hshX2_t]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h0 := quad_ge_ts_mono hsr (ts := 0.543) (t := t) (A0 := 0) (q := 2.709)
          (B1 := 1.908) (B0 := 0) (Bm1 := 0) (C := -2)
          (by norm_num) h1.le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have hrw : (1.908 * t + 0 + 0 / t) * sr = 1.908 * X := by dsimp [X]; ring
        dsimp [base]; linarith only [h0, hqA, hrw]
      · have h0 := quad_ge_ts_mono hsr (ts := 0.543) (t := t) (A0 := 0.44) (q := 2.709)
          (B1 := 4.268) (B0 := 0) (Bm1 := 2.080) (C := 2.44)
          (by norm_num) h1.le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have hrw : (4.268 * t + 0 + 2.080 / t) * sr = 4.268 * X + 2.080 * (sr / t) := by dsimp [X]; ring
        dsimp [base, ca, n]; linarith only [h0, hqA, hrw]
      · have h0 := quad_ge_ts_sq hsr (ts := 0.543) (t := t) (A0 := 2.24) (q := 2.709)
          (B1 := 16.928) (B0 := 0) (Bm1 := 1.4804) (C := 10)
          (by norm_num) h1.le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have hrw : (16.928 * t + 0 + 1.4804 / t) * sr = 16.928 * X + 1.4804 * (sr / t) := by dsimp [X]; ring
        dsimp [base, cb, n]; linarith only [h0, hqA, hg3_lin, hrw]
      · have h0 := quad_ge_ts_sq hsr (ts := 0.543) (t := t) (A0 := 2.68) (q := 2.709)
          (B1 := 19.288) (B0 := 0) (Bm1 := 3.5604) (C := 14.44)
          (by norm_num) h1.le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have hrw : (19.288 * t + 0 + 3.5604 / t) * sr = 19.288 * X + 3.5604 * (sr / t) := by dsimp [X]; ring
        dsimp [base, ca, cb, n]; linarith only [h0, hqA, hg3_lin, hrw]
    · push Not at h2
      by_cases h3 : t ≤ 1.089
      · have hdm : d2 ≤ 0.1896 := by rw [hd2_eq, div_le_iff₀ hsr_pos]; nlinarith only [h3, hsr]
        have hq3 : 2.372 ≤ 3.375 - 6.75 * d2 + 7.71 * d2 ^ 2 :=
          le_trans (by norm_num) (q_neg_mono hdm (by norm_num))
        have hqA : 2.372 * t ^ 2 * sr ^ 2 ≤ (3.375 - 6.75 * d2 + 7.71 * d2 ^ 2) * sh * X ^ 2 := by
          have ha := mul_le_mul_of_nonneg_right hq3 hshX2_nn
          linarith only [ha, hshX2_t]
        refine ⟨?_, ?_, ?_, ?_⟩
        · have h0 := quad_ge_ts_mono hsr (ts := 0.65) (t := t) (A0 := 0) (q := 2.372)
            (B1 := 1.908) (B0 := 0) (Bm1 := 0) (C := -2)
            (by norm_num) h2.le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          have hrw : (1.908 * t + 0 + 0 / t) * sr = 1.908 * X := by dsimp [X]; ring
          dsimp [base]; linarith only [h0, hqA, hrw]
        · have h0 := quad_ge_ts_mono hsr (ts := 0.65) (t := t) (A0 := 0.44) (q := 2.372)
            (B1 := 4.268) (B0 := 0) (Bm1 := 2.080) (C := 2.44)
            (by norm_num) h2.le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          have hrw : (4.268 * t + 0 + 2.080 / t) * sr = 4.268 * X + 2.080 * (sr / t) := by dsimp [X]; ring
          dsimp [base, ca, n]; linarith only [h0, hqA, hrw]
        · have h0 := quad_ge_ts_mono hsr (ts := 0.65) (t := t) (A0 := 2.24) (q := 2.372)
            (B1 := 16.928) (B0 := 0) (Bm1 := 1.4804) (C := 10)
            (by norm_num) h2.le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          have hrw : (16.928 * t + 0 + 1.4804 / t) * sr = 16.928 * X + 1.4804 * (sr / t) := by dsimp [X]; ring
          dsimp [base, cb, n]; linarith only [h0, hqA, hg3_lin, hrw]
        · have h0 := quad_ge_ts_sq hsr (ts := 0.65) (t := t) (A0 := 2.68) (q := 2.372)
            (B1 := 19.288) (B0 := 0) (Bm1 := 3.5604) (C := 14.44)
            (by norm_num) h2.le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          have hrw : (19.288 * t + 0 + 3.5604 / t) * sr = 19.288 * X + 3.5604 * (sr / t) := by dsimp [X]; ring
          dsimp [base, ca, cb, n]; linarith only [h0, hqA, hg3_lin, hrw]
      · push Not at h3
        have hq4 : 2.136 ≤ 3.375 - 6.75 * d2 + 7.71 * d2 ^ 2 :=
          le_trans (by norm_num) (q_neg_mono hd2_hi (by norm_num))
        have hqA : 2.136 * t ^ 2 * sr ^ 2 ≤ (3.375 - 6.75 * d2 + 7.71 * d2 ^ 2) * sh * X ^ 2 := by
          have ha := mul_le_mul_of_nonneg_right hq4 hshX2_nn
          linarith only [ha, hshX2_t]
        refine ⟨?_, ?_, ?_, ?_⟩
        · have h0 := quad_ge_ts_mono hsr (ts := 1.089) (t := t) (A0 := 0) (q := 2.136)
            (B1 := 1.908) (B0 := 0) (Bm1 := 0) (C := -2)
            (by norm_num) h3.le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          have hrw : (1.908 * t + 0 + 0 / t) * sr = 1.908 * X := by dsimp [X]; ring
          dsimp [base]; linarith only [h0, hqA, hrw]
        · have h0 := quad_ge_ts_mono hsr (ts := 1.089) (t := t) (A0 := 0.44) (q := 2.136)
            (B1 := 4.268) (B0 := 0) (Bm1 := 2.080) (C := 2.44)
            (by norm_num) h3.le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          have hrw : (4.268 * t + 0 + 2.080 / t) * sr = 4.268 * X + 2.080 * (sr / t) := by dsimp [X]; ring
          dsimp [base, ca, n]; linarith only [h0, hqA, hrw]
        · have h0 := quad_ge_ts_mono hsr (ts := 1.089) (t := t) (A0 := 2.24) (q := 2.136)
            (B1 := 6.572) (B0 := 11.276) (Bm1 := 1.4804) (C := 10)
            (by norm_num) h3.le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          have hrw : (6.572 * t + 11.276 + 1.4804 / t) * sr =
              6.572 * X + 11.276 * sr + 1.4804 * (sr / t) := by dsimp [X]; ring
          dsimp [base, cb, n]; linarith only [h0, hqA, hg3_cap, hrw]
        · have h0 := quad_ge_ts_mono hsr (ts := 1.089) (t := t) (A0 := 2.68) (q := 2.136)
            (B1 := 8.932) (B0 := 11.276) (Bm1 := 3.5604) (C := 14.44)
            (by norm_num) h3.le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          have hrw : (8.932 * t + 11.276 + 3.5604 / t) * sr =
              8.932 * X + 11.276 * sr + 3.5604 * (sr / t) := by dsimp [X]; ring
          dsimp [base, ca, cb, n]; linarith only [h0, hqA, hg3_cap, hrw]

/-- Case II-1, `φ < 0`, Pair 3 branch (`w = 0.73`): proves `> 1` for all `n ≥ 33`. -/
lemma num_II1_3m {sr t sh d2 : ℝ} (hsr : 5.7445 ≤ sr) (ht0 : 0 < t)
    (hsh_lo : 1 ≤ sh) (hsh_hi : sh ≤ 4 / 3)
    (hd2_eq : d2 = t / sr) (hd2_hi : d2 ≤ 0.2616)
    (hE : 1 ≤ (3.375 + 2.915 * d2 ^ 2) * sh * t ^ 2) :
    let n : ℝ := sr ^ 2
    let X : ℝ := t * sr
    let g3 : ℝ := -min (2.589 * X) (2.819 * sr)
    let base : ℝ := (3.375 - 6.75 * d2 + 7.71 * d2 ^ 2) * sh * X ^ 2 + 2 - 2.520 * X + 0.54 * g3
    let ca : ℝ := 0.54 * n - 4.54 - 2.430 * X - 1.947 * (sr / t)
    let cb : ℝ := 0.92 * n - 6 + 2 * g3 - 0.720 * (sr / t)
    1 < base + min 0 ca + min 0 (2 * cb) := by
  intro n X g3 base ca cb
  have hsr_pos : 0 < sr := by linarith only [hsr]
  have hX_nn : 0 ≤ X := mul_nonneg ht0.le hsr_pos.le
  have hd2_nn : 0 ≤ d2 := by rw [hd2_eq]; positivity
  have hshX2_nn : 0 ≤ sh * X ^ 2 := mul_nonneg (by linarith only [hsh_lo]) (sq_nonneg X)
  have ht_lo : 0.457 ≤ t := by
    have he_ub : 3.375 + 2.915 * d2 ^ 2 ≤ 3.575 := by nlinarith only [hd2_nn, hd2_hi]
    have h1 : 1 ≤ 3.575 * (4 / 3) * t ^ 2 := by
      have hsh_t : 0 ≤ sh * t ^ 2 := mul_nonneg (by linarith only [hsh_lo]) (sq_nonneg t)
      have ha : (3.375 + 2.915 * d2 ^ 2) * (sh * t ^ 2) ≤ 3.575 * (sh * t ^ 2) :=
        mul_le_mul_of_nonneg_right he_ub hsh_t
      have hb : 3.575 * (sh * t ^ 2) ≤ 3.575 * ((4 / 3) * t ^ 2) := by
        nlinarith only [hsh_hi, sq_nonneg t]
      linarith only [hE, ha, hb]
    have hsq : 0.457 ^ 2 ≤ t ^ 2 := by linarith only [h1]
    nlinarith only [hsq, ht0]
  have hg3_lin : -2.589 * X ≤ g3 := by dsimp [g3]; linarith only [min_le_left (2.589 * X) (2.819 * sr)]
  have hg3_cap : -2.819 * sr ≤ g3 := by dsimp [g3]; linarith only [min_le_right (2.589 * X) (2.819 * sr)]
  have hshX2_t : t ^ 2 * sr ^ 2 ≤ sh * X ^ 2 := by
    have hrw : sh * X ^ 2 = sh * (t ^ 2 * sr ^ 2) := by dsimp [X]; ring
    nlinarith only [hrw, hsh_lo, mul_nonneg (sq_nonneg t) (sq_nonneg sr)]
  suffices h4 : 1 < base ∧ 1 < base + ca ∧ 1 < base + 2 * cb ∧ 1 < base + ca + 2 * cb by
    rcases le_total 0 ca with hca | hca <;> rcases le_total 0 (2 * cb) with hcb | hcb
    · rw [min_eq_left hca, min_eq_left hcb]; linarith only [h4.1]
    · rw [min_eq_left hca, min_eq_right hcb]; linarith only [h4.2.2.1]
    · rw [min_eq_right hca, min_eq_left hcb]; linarith only [h4.2.1]
    · rw [min_eq_right hca, min_eq_right hcb]; linarith only [h4.2.2.2]
  by_cases h1 : t ≤ 0.543
  · have hdm : d2 ≤ 0.09453 := by rw [hd2_eq, div_le_iff₀ hsr_pos]; nlinarith only [h1, hsr]
    have he1 : 3.375 + 2.915 * d2 ^ 2 ≤ 3.402 := by nlinarith only [hd2_nn, hdm]
    have hq1 : 2.805 ≤ 3.375 - 6.75 * d2 + 7.71 * d2 ^ 2 :=
      le_trans (by norm_num) (q_neg_mono hdm (by norm_num))
    have hshX2_E : sr ^ 2 / 3.402 ≤ sh * X ^ 2 := by
      have hrw : sh * X ^ 2 = sh * t ^ 2 * sr ^ 2 := by dsimp [X]; ring
      have hsh_t : 0 ≤ sh * t ^ 2 := mul_nonneg (by linarith only [hsh_lo]) (sq_nonneg t)
      have h1' : 1 ≤ 3.402 * (sh * t ^ 2) := by
        have ha : (3.375 + 2.915 * d2 ^ 2) * (sh * t ^ 2) ≤ 3.402 * (sh * t ^ 2) :=
          mul_le_mul_of_nonneg_right he1 hsh_t
        linarith only [hE, ha]
      have hmul := mul_le_mul_of_nonneg_right h1' (sq_nonneg sr)
      have hmul' : sr ^ 2 ≤ 3.402 * (sh * X ^ 2) := by
        calc sr ^ 2 = 1 * sr ^ 2 := by ring
          _ ≤ 3.402 * (sh * t ^ 2) * sr ^ 2 := hmul
          _ = 3.402 * (sh * X ^ 2) := by rw [hrw]; ring
      exact (div_le_iff₀ (by norm_num)).2 (by linarith only [hmul'])
    have hqA : (2.805 / 3.402) * sr ^ 2 ≤ (3.375 - 6.75 * d2 + 7.71 * d2 ^ 2) * sh * X ^ 2 := by
      have ha := mul_le_mul_of_nonneg_right hq1 hshX2_nn
      have hrw : (3.375 - 6.75 * d2 + 7.71 * d2 ^ 2) * sh * X ^ 2 =
          (3.375 - 6.75 * d2 + 7.71 * d2 ^ 2) * (sh * X ^ 2) := by ring
      have hrw2 : (2.805 / 3.402) * sr ^ 2 = 2.805 * (sr ^ 2 / 3.402) := by ring
      linarith only [ha, hrw, hrw2, hshX2_E]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h0 := quad_sr_gt_one hsr (A := 2.805 / 3.402) (B := 3.919 * 0.543) (C := -2)
        (by norm_num) (by norm_num) (by norm_num)
      have hX_ub : X ≤ 0.543 * sr := by dsimp [X]; nlinarith only [h1, hsr_pos]
      dsimp [base]; linarith only [h0, hqA, hg3_lin, hX_ub, hX_nn]
    · have hc := convex_t_inv_le (ta := 0.457) (tb := 0.543) (t := t) (B1 := 6.349)
        (Bm1 := 1.947) (M := 7.163) (by norm_num) ht_lo h1 (by norm_num) (by norm_num) (by norm_num)
      have h0 := quad_sr_gt_one hsr (A := 0.54 + 2.805 / 3.402) (B := 7.163) (C := 2.54)
        (by norm_num) (by norm_num) (by norm_num)
      have hrw : 6.349 * X + 1.947 * (sr / t) = (6.349 * t + 1.947 / t) * sr := by dsimp [X]; ring
      have hcs := mul_le_mul_of_nonneg_right hc hsr_pos.le
      dsimp [base, ca, n]; linarith only [h0, hqA, hg3_lin, hrw, hcs, hX_nn]
    · have hc := convex_t_inv_le (ta := 0.457) (tb := 0.543) (t := t) (B1 := 14.275)
        (Bm1 := 1.440) (M := 10.405) (by norm_num) ht_lo h1 (by norm_num) (by norm_num) (by norm_num)
      have h0 := quad_sr_gt_one hsr (A := 1.84 + 2.805 / 3.402) (B := 10.405) (C := 10)
        (by norm_num) (by norm_num) (by norm_num)
      have hrw : 14.275 * X + 1.440 * (sr / t) = (14.275 * t + 1.440 / t) * sr := by dsimp [X]; ring
      have hcs := mul_le_mul_of_nonneg_right hc hsr_pos.le
      dsimp [base, cb, n]; linarith only [h0, hqA, hg3_lin, hrw, hcs, hX_nn]
    · have hc := convex_t_inv_le (ta := 0.457) (tb := 0.543) (t := t) (B1 := 16.705)
        (Bm1 := 3.387) (M := 15.310) (by norm_num) ht_lo h1 (by norm_num) (by norm_num) (by norm_num)
      have h0 := quad_sr_gt_one hsr (A := 2.38 + 2.805 / 3.402) (B := 15.310) (C := 14.54)
        (by norm_num) (by norm_num) (by norm_num)
      have hrw : 16.705 * X + 3.387 * (sr / t) = (16.705 * t + 3.387 / t) * sr := by dsimp [X]; ring
      have hcs := mul_le_mul_of_nonneg_right hc hsr_pos.le
      dsimp [base, ca, cb, n]; linarith only [h0, hqA, hg3_lin, hrw, hcs, hX_nn]
  · push Not at h1
    by_cases h2 : t ≤ 0.65
    · have hdm : d2 ≤ 0.1132 := by rw [hd2_eq, div_le_iff₀ hsr_pos]; nlinarith only [h2, hsr]
      have hq2 : 2.709 ≤ 3.375 - 6.75 * d2 + 7.71 * d2 ^ 2 :=
        le_trans (by norm_num) (q_neg_mono hdm (by norm_num))
      have hqA : 2.709 * t ^ 2 * sr ^ 2 ≤ (3.375 - 6.75 * d2 + 7.71 * d2 ^ 2) * sh * X ^ 2 := by
        have ha := mul_le_mul_of_nonneg_right hq2 hshX2_nn
        have hrw : (3.375 - 6.75 * d2 + 7.71 * d2 ^ 2) * sh * X ^ 2 =
            (3.375 - 6.75 * d2 + 7.71 * d2 ^ 2) * (sh * X ^ 2) := by ring
        linarith only [ha, hrw, hshX2_t]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h0 := quad_ge_ts_mono hsr (ts := 0.543) (t := t) (A0 := 0) (q := 2.709)
          (B1 := 3.919) (B0 := 0) (Bm1 := 0) (C := -2)
          (by norm_num) h1.le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have hrw : (3.919 * t + 0 + 0 / t) * sr = 3.919 * X := by dsimp [X]; ring
        dsimp [base]; linarith only [h0, hqA, hg3_lin, hrw, hX_nn]
      · have h0 := quad_ge_ts_mono hsr (ts := 0.543) (t := t) (A0 := 0.54) (q := 2.709)
          (B1 := 6.349) (B0 := 0) (Bm1 := 1.947) (C := 2.54)
          (by norm_num) h1.le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have hrw : (6.349 * t + 0 + 1.947 / t) * sr = 6.349 * X + 1.947 * (sr / t) := by dsimp [X]; ring
        dsimp [base, ca, n]; linarith only [h0, hqA, hg3_lin, hrw, hX_nn]
      · have h0 := quad_ge_ts_mono hsr (ts := 0.543) (t := t) (A0 := 1.84) (q := 2.709)
          (B1 := 14.275) (B0 := 0) (Bm1 := 1.440) (C := 10)
          (by norm_num) h1.le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have hrw : (14.275 * t + 0 + 1.440 / t) * sr = 14.275 * X + 1.440 * (sr / t) := by dsimp [X]; ring
        dsimp [base, cb, n]; linarith only [h0, hqA, hg3_lin, hrw, hX_nn]
      · have h0 := quad_ge_ts_mono hsr (ts := 0.543) (t := t) (A0 := 2.38) (q := 2.709)
          (B1 := 16.705) (B0 := 0) (Bm1 := 3.387) (C := 14.54)
          (by norm_num) h1.le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have hrw : (16.705 * t + 0 + 3.387 / t) * sr = 16.705 * X + 3.387 * (sr / t) := by dsimp [X]; ring
        dsimp [base, ca, cb, n]; linarith only [h0, hqA, hg3_lin, hrw, hX_nn]
    · push Not at h2
      by_cases h3 : t ≤ 1.089
      · have hdm : d2 ≤ 0.1896 := by rw [hd2_eq, div_le_iff₀ hsr_pos]; nlinarith only [h3, hsr]
        have hq3 : 2.372 ≤ 3.375 - 6.75 * d2 + 7.71 * d2 ^ 2 :=
          le_trans (by norm_num) (q_neg_mono hdm (by norm_num))
        have hqA : 2.372 * t ^ 2 * sr ^ 2 ≤ (3.375 - 6.75 * d2 + 7.71 * d2 ^ 2) * sh * X ^ 2 := by
          have ha := mul_le_mul_of_nonneg_right hq3 hshX2_nn
          have hrw : (3.375 - 6.75 * d2 + 7.71 * d2 ^ 2) * sh * X ^ 2 =
              (3.375 - 6.75 * d2 + 7.71 * d2 ^ 2) * (sh * X ^ 2) := by ring
          linarith only [ha, hrw, hshX2_t]
        refine ⟨?_, ?_, ?_, ?_⟩
        · have h0 := quad_ge_ts_mono hsr (ts := 0.65) (t := t) (A0 := 0) (q := 2.372)
            (B1 := 3.919) (B0 := 0) (Bm1 := 0) (C := -2)
            (by norm_num) h2.le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          have hrw : (3.919 * t + 0 + 0 / t) * sr = 3.919 * X := by dsimp [X]; ring
          dsimp [base]; linarith only [h0, hqA, hg3_lin, hrw, hX_nn]
        · have h0 := quad_ge_ts_mono hsr (ts := 0.65) (t := t) (A0 := 0.54) (q := 2.372)
            (B1 := 6.349) (B0 := 0) (Bm1 := 1.947) (C := 2.54)
            (by norm_num) h2.le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          have hrw : (6.349 * t + 0 + 1.947 / t) * sr = 6.349 * X + 1.947 * (sr / t) := by dsimp [X]; ring
          dsimp [base, ca, n]; linarith only [h0, hqA, hg3_lin, hrw, hX_nn]
        · have h0 := quad_ge_ts_mono hsr (ts := 0.65) (t := t) (A0 := 1.84) (q := 2.372)
            (B1 := 14.275) (B0 := 0) (Bm1 := 1.440) (C := 10)
            (by norm_num) h2.le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          have hrw : (14.275 * t + 0 + 1.440 / t) * sr = 14.275 * X + 1.440 * (sr / t) := by dsimp [X]; ring
          dsimp [base, cb, n]; linarith only [h0, hqA, hg3_lin, hrw, hX_nn]
        · have h0 := quad_ge_ts_mono hsr (ts := 0.65) (t := t) (A0 := 2.38) (q := 2.372)
            (B1 := 16.705) (B0 := 0) (Bm1 := 3.387) (C := 14.54)
            (by norm_num) h2.le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          have hrw : (16.705 * t + 0 + 3.387 / t) * sr = 16.705 * X + 3.387 * (sr / t) := by dsimp [X]; ring
          dsimp [base, ca, cb, n]; linarith only [h0, hqA, hg3_lin, hrw, hX_nn]
      · push Not at h3
        have hq4 : 2.136 ≤ 3.375 - 6.75 * d2 + 7.71 * d2 ^ 2 :=
          le_trans (by norm_num) (q_neg_mono hd2_hi (by norm_num))
        have hqA : 2.136 * t ^ 2 * sr ^ 2 ≤ (3.375 - 6.75 * d2 + 7.71 * d2 ^ 2) * sh * X ^ 2 := by
          have ha := mul_le_mul_of_nonneg_right hq4 hshX2_nn
          linarith only [ha, hshX2_t]
        refine ⟨?_, ?_, ?_, ?_⟩
        · have h0 := quad_ge_ts_mono hsr (ts := 1.089) (t := t) (A0 := 0) (q := 2.136)
            (B1 := 2.520) (B0 := 1.523) (Bm1 := 0) (C := -2)
            (by norm_num) h3.le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          have hrw : (2.520 * t + 1.523 + 0 / t) * sr = 2.520 * X + 1.523 * sr := by dsimp [X]; ring
          dsimp [base]; linarith only [h0, hqA, hg3_cap, hrw, hsr_pos]
        · have h0 := quad_ge_ts_mono hsr (ts := 1.089) (t := t) (A0 := 0.54) (q := 2.136)
            (B1 := 4.950) (B0 := 1.523) (Bm1 := 1.947) (C := 2.54)
            (by norm_num) h3.le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          have hrw : (4.950 * t + 1.523 + 1.947 / t) * sr =
              4.950 * X + 1.523 * sr + 1.947 * (sr / t) := by dsimp [X]; ring
          dsimp [base, ca, n]; linarith only [h0, hqA, hg3_cap, hrw, hsr_pos]
        · have h0 := quad_ge_ts_mono hsr (ts := 1.089) (t := t) (A0 := 1.84) (q := 2.136)
            (B1 := 2.520) (B0 := 12.799) (Bm1 := 1.440) (C := 10)
            (by norm_num) h3.le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          have hrw : (2.520 * t + 12.799 + 1.440 / t) * sr =
              2.520 * X + 12.799 * sr + 1.440 * (sr / t) := by dsimp [X]; ring
          dsimp [base, cb, n]; linarith only [h0, hqA, hg3_cap, hrw, hsr_pos]
        · have h0 := quad_ge_ts_mono hsr (ts := 1.089) (t := t) (A0 := 2.38) (q := 2.136)
            (B1 := 4.950) (B0 := 12.799) (Bm1 := 3.387) (C := 14.54)
            (by norm_num) h3.le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          have hrw : (4.950 * t + 12.799 + 3.387 / t) * sr =
              4.950 * X + 12.799 * sr + 3.387 * (sr / t) := by dsimp [X]; ring
          dsimp [base, ca, cb, n]; linarith only [h0, hqA, hg3_cap, hrw, hsr_pos]

end

end CheeseCutM
