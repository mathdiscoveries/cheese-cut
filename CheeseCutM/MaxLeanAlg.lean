/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CheeseCutM.TheoremA

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic & Convexity Bounds for Unconditional Theorem A (`n ≥ 33`)

Pure-kernel real-algebraic helper lemmas lowering the unconditional analytic threshold
of `CheeseCutM.TheoremA` from `n ≥ 700` to `n ≥ 33`:

* Elementary convexity and quadratic endpoint lemmas (`convex_t_inv_le`, `quad_sr_gt_one`,
  `quad_ge_ts_mono`, `quad_ge_ts_sq`, `linear_on_interval_ge`).
* Exact third-order tangent identities for `Q` and `E` (`one_sub_div_sq_ident`,
  `inv_s_ident`, `eta_pow_identities`, `phi_cubic_le_sh`, `q_neg_mono`).
* Uniform polynomial `κ² E` bounds for `φ ≥ 0` (`poly_k1E_pos`) and `φ < 0`
  (`poly_k2E_neg`, `poly_k1E_neg`).
-/

@[expose] public section

namespace CheeseCutM

noncomputable section

/-! ### Elementary 1D optimization & convexity helpers -/

/-- For `0 < ta ≤ t ≤ tb` and `B1 ≥ 0`, the convex function `B1 t + Bm1 / t`
is maximized on `[ta, tb]` at one of the two endpoints `ta` or `tb`. -/
lemma convex_t_inv_le {ta tb t B1 Bm1 M : ℝ}
    (hta : 0 < ta) (hlo : ta ≤ t) (hhi : t ≤ tb) (hB1 : 0 ≤ B1)
    (ha : B1 * ta + Bm1 / ta ≤ M) (hb : B1 * tb + Bm1 / tb ≤ M) :
    B1 * t + Bm1 / t ≤ M := by
  have ht : 0 < t := lt_of_lt_of_le hta hlo
  have htb : 0 < tb := lt_of_lt_of_le ht hhi
  by_cases heq : ta = tb
  · have hteq : t = ta := le_antisymm (heq ▸ hhi) hlo
    rwa [hteq]
  · have hdiff : 0 < tb - ta := sub_pos.2 (lt_of_le_of_ne (le_trans hlo hhi) heq)
    have hpa : 0 ≤ M * ta - (B1 * ta ^ 2 + Bm1) := by
      have h1 := (div_le_iff₀ hta).1 (by linarith only [ha] : Bm1 / ta ≤ M - B1 * ta)
      nlinarith only [h1]
    have hpb : 0 ≤ M * tb - (B1 * tb ^ 2 + Bm1) := by
      have h1 := (div_le_iff₀ htb).1 (by linarith only [hb] : Bm1 / tb ≤ M - B1 * tb)
      nlinarith only [h1]
    have hkey : (tb - ta) * (M * t - (B1 * t ^ 2 + Bm1)) =
        (tb - ta) * B1 * (tb - t) * (t - ta) +
        (tb - t) * (M * ta - (B1 * ta ^ 2 + Bm1)) +
        (t - ta) * (M * tb - (B1 * tb ^ 2 + Bm1)) := by ring
    have hnn1 : 0 ≤ (tb - ta) * B1 * (tb - t) * (t - ta) := by
      have h1 : 0 ≤ (tb - ta) * B1 := mul_nonneg hdiff.le hB1
      have h2 : 0 ≤ (tb - t) * (t - ta) := mul_nonneg (by linarith only [hhi]) (by linarith only [hlo])
      nlinarith only [h1, h2]
    have hnn2 : 0 ≤ (tb - t) * (M * ta - (B1 * ta ^ 2 + Bm1)) :=
      mul_nonneg (by linarith only [hhi]) hpa
    have hnn3 : 0 ≤ (t - ta) * (M * tb - (B1 * tb ^ 2 + Bm1)) :=
      mul_nonneg (by linarith only [hlo]) hpb
    have hprod : 0 ≤ (tb - ta) * (M * t - (B1 * t ^ 2 + Bm1)) := by
      linarith only [hkey, hnn1, hnn2, hnn3]
    have hpt : 0 ≤ M * t - (B1 * t ^ 2 + Bm1) := nonneg_of_mul_nonneg_right hprod hdiff
    have hdiv : Bm1 / t ≤ M - B1 * t := (div_le_iff₀ ht).2 (by nlinarith only [hpt])
    linarith only [hdiv]

/-- Quadratic positivity for `sr ≥ 5.7445` (`sr² = n ≥ 33`):
if `A ≥ 0`, `B ≤ 2 A * 5.7445`, and `A * 5.7445² - B * 5.7445 - C > 1`,
then `A * sr² - B * sr - C > 1` for all `sr ≥ 5.7445`. -/
lemma quad_sr_gt_one {sr A B C : ℝ} (hsr : 5.7445 ≤ sr) (hA : 0 ≤ A)
    (hsl : B ≤ 2 * A * 5.7445) (hval : 1 < A * 5.7445 ^ 2 - B * 5.7445 - C) :
    1 < A * sr ^ 2 - B * sr - C := by
  have hexp : A * sr ^ 2 - B * sr - C =
      (A * 5.7445 ^ 2 - B * 5.7445 - C) +
      (2 * A * 5.7445 - B) * (sr - 5.7445) + A * (sr - 5.7445) ^ 2 := by ring
  have h1 : 0 ≤ (2 * A * 5.7445 - B) * (sr - 5.7445) :=
    mul_nonneg (by linarith only [hsl]) (by linarith only [hsr])
  have h2 : 0 ≤ A * (sr - 5.7445) ^ 2 := mul_nonneg hA (sq_nonneg _)
  linarith only [hexp, hval, h1, h2]

/-- Monotone quadratic bound for `t ≥ ts > 0` and `sr ≥ 5.7445`. -/
lemma quad_ge_ts_mono {sr t ts A0 q B1 B0 Bm1 C : ℝ}
    (hsr : 5.7445 ≤ sr) (hts : 0 < ts) (ht : ts ≤ t)
    (hA0 : 0 ≤ A0) (hq : 0 < q) (hBm1 : 0 ≤ Bm1)
    (hmono : B1 ≤ 2 * q * ts * 5.7445)
    (hsl : B1 * ts + B0 + Bm1 / ts ≤ 2 * (A0 + q * ts ^ 2) * 5.7445)
    (hval : 1 < (A0 + q * ts ^ 2) * 5.7445 ^ 2 - (B1 * ts + B0 + Bm1 / ts) * 5.7445 - C) :
    1 < (A0 + q * t ^ 2) * sr ^ 2 - (B1 * t + B0 + Bm1 / t) * sr - C := by
  have hsr_pos : 0 < sr := by linarith only [hsr]
  have hinv : Bm1 / t ≤ Bm1 / ts := div_le_div_of_nonneg_left hBm1 hts ht
  have hdiff : (q * t ^ 2 * sr ^ 2 - B1 * t * sr) - (q * ts ^ 2 * sr ^ 2 - B1 * ts * sr) =
      (t - ts) * sr * (2 * q * ts * sr - B1) + q * (t - ts) ^ 2 * sr ^ 2 := by ring
  have h1 : 0 ≤ (t - ts) * sr * (2 * q * ts * sr - B1) := by
    have hqts : 0 ≤ 2 * q * ts := by positivity
    have h2 : 0 ≤ 2 * q * ts * sr - B1 := by nlinarith only [hmono, hsr, hqts]
    exact mul_nonneg (mul_nonneg (by linarith only [ht]) hsr_pos.le) h2
  have h2 : 0 ≤ q * (t - ts) ^ 2 * sr ^ 2 := by positivity
  have hbase : 1 < (A0 + q * ts ^ 2) * sr ^ 2 - (B1 * ts + B0 + Bm1 / ts) * sr - C :=
    quad_sr_gt_one hsr (by positivity) hsl hval
  have hinv_sr : (Bm1 / t) * sr ≤ (Bm1 / ts) * sr := mul_le_mul_of_nonneg_right hinv hsr_pos.le
  linarith only [hdiff, h1, h2, hbase, hinv_sr]

/-- Complete-the-square quadratic bound for `t ≥ ts > 0` and `sr ≥ 5.7445`
when `2 q ts * 5.7445 < B1`. -/
lemma quad_ge_ts_sq {sr t ts A0 q B1 B0 Bm1 C : ℝ}
    (hsr : 5.7445 ≤ sr) (hts : 0 < ts) (ht : ts ≤ t)
    (hA0 : 0 ≤ A0) (hq : 0 < q) (hBm1 : 0 ≤ Bm1)
    (hsl : B0 + Bm1 / ts ≤ 2 * A0 * 5.7445)
    (hval : 1 < A0 * 5.7445 ^ 2 - (B0 + Bm1 / ts) * 5.7445 - (C + B1 ^ 2 / (4 * q))) :
    1 < (A0 + q * t ^ 2) * sr ^ 2 - (B1 * t + B0 + Bm1 / t) * sr - C := by
  have hsr_pos : 0 < sr := by linarith only [hsr]
  have hinv : Bm1 / t ≤ Bm1 / ts := div_le_div_of_nonneg_left hBm1 hts ht
  have hinv_sr : (Bm1 / t) * sr ≤ (Bm1 / ts) * sr := mul_le_mul_of_nonneg_right hinv hsr_pos.le
  have hsq : -(B1 ^ 2 / (4 * q)) ≤ q * t ^ 2 * sr ^ 2 - B1 * t * sr := by
    have hcomp : q * t ^ 2 * sr ^ 2 - B1 * t * sr + B1 ^ 2 / (4 * q) =
        q * (t * sr - B1 / (2 * q)) ^ 2 := by field_simp [ne_of_gt hq]; ring
    have hnn : 0 ≤ q * (t * sr - B1 / (2 * q)) ^ 2 := mul_nonneg hq.le (sq_nonneg _)
    linarith only [hcomp, hnn]
  have hbase : 1 < A0 * sr ^ 2 - (B0 + Bm1 / ts) * sr - (C + B1 ^ 2 / (4 * q)) :=
    quad_sr_gt_one hsr hA0 hsl hval
  linarith only [hinv_sr, hsq, hbase]

/-- Linear function on a closed interval `[a, b]` is bounded below by its endpoints. -/
lemma linear_on_interval_ge {x a b c0 c1 L : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (hfa : L < c0 + c1 * a) (hfb : L < c0 + c1 * b) : L < c0 + c1 * x := by
  rcases le_total 0 c1 with hc | hc
  · nlinarith only [ha, hc, hfa]
  · nlinarith only [hb, hc, hfb]

/-! ### Exact algebraic identities for `Q`, `E`, and `(η₁, η₂, η₃)` -/

/-- Exact tangent remainder for `(1 - s) / s²` at `s = 2/3 + η`. -/
theorem one_sub_div_sq_ident {s η : ℝ} (hs : s ≠ 0) (hη : s = 2 / 3 + η) :
    (1 - s) / s ^ 2 - (3 / 4 - 9 / 2 * η) = 3 * η ^ 2 * (7 + 6 * η) / (4 * s ^ 2) := by
  field_simp [hs]
  rw [hη]
  ring

/-- Exact tangent remainder for `1 / s` at `s = 2/3 + η`. -/
theorem inv_s_ident {s η : ℝ} (hs : s ≠ 0) (hη : s = 2 / 3 + η) :
    1 / s = 3 / 2 - 9 / 4 * η + 9 / 4 * η ^ 2 / s := by
  field_simp [hs]
  rw [hη]
  ring

/-- Exact sum-of-cubes and sum-of-fourth-powers identities for `(η₁, η₂, η₃)`. -/
theorem eta_pow_identities {u w d2 phi sh η₁ η₂ η₃ : ℝ}
    (hd2 : d2 = u + w) (hd2_ne : d2 ≠ 0)
    (hη1 : η₁ = (2 * u + w) / 3) (hη2 : η₂ = (w - u) / 3) (hη3 : η₃ = -(u + 2 * w) / 3)
    (hphi : phi = η₂ / d2) (hsh : sh = 1 + 3 * phi ^ 2) :
    η₁ = (1 - phi) * d2 / 2 ∧
    η₂ = phi * d2 ∧
    η₃ = -(1 + phi) * d2 / 2 ∧
    η₁ ^ 2 + η₂ ^ 2 + η₃ ^ 2 = sh * d2 ^ 2 / 2 ∧
    η₁ ^ 3 + η₂ ^ 3 + η₃ ^ 3 = -(3 / 4) * phi * (1 - phi ^ 2) * d2 ^ 3 ∧
    η₁ ^ 4 + η₂ ^ 4 + η₃ ^ 4 = sh ^ 2 * d2 ^ 4 / 8 := by
  have huw : u + w ≠ 0 := hd2 ▸ hd2_ne
  have h1 : η₁ = (1 - phi) * d2 / 2 := by
    rw [hphi, hη1, hη2, hd2]; field_simp [huw]; ring
  have h2 : η₂ = phi * d2 := by
    rw [hphi]; field_simp [hd2_ne]
  have h3 : η₃ = -(1 + phi) * d2 / 2 := by
    rw [hphi, hη3, hη2, hd2]; field_simp [huw]; ring
  refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
  · rw [h1, h2, h3, hsh]; ring
  · rw [h1, h2, h3]; ring
  · rw [h1, h2, h3, hsh]; ring

/-- Uniform bound `|φ(1 - φ²)| ≤ (2/9)(1 + 3 φ²)` for `φ ∈ [-1/3, 1/3]`. -/
lemma phi_cubic_le_sh {phi : ℝ} (hlo : -1 / 3 ≤ phi) (hhi : phi ≤ 1 / 3) :
    -(2 / 9) * (1 + 3 * phi ^ 2) ≤ phi * (1 - phi ^ 2) ∧
    phi * (1 - phi ^ 2) ≤ (2 / 9) * (1 + 3 * phi ^ 2) := by
  constructor
  · have hfac : phi * (1 - phi ^ 2) + (2 / 9) * (1 + 3 * phi ^ 2) =
        (1 + 3 * phi) * (2 + 3 * phi - 3 * phi ^ 2) / 9 := by ring
    have hq : 0 ≤ 2 + 3 * phi - 3 * phi ^ 2 := by nlinarith only [hlo, hhi]
    have hp : 0 ≤ 1 + 3 * phi := by linarith only [hlo]
    nlinarith only [hfac, hq, hp]
  · have hfac : (2 / 9) * (1 + 3 * phi ^ 2) - phi * (1 - phi ^ 2) =
        (1 - 3 * phi) * (2 - 3 * phi - 3 * phi ^ 2) / 9 := by ring
    have hq : 0 ≤ 2 - 3 * phi - 3 * phi ^ 2 := by nlinarith only [hlo, hhi]
    have hp : 0 ≤ 1 - 3 * phi := by linarith only [hhi]
    nlinarith only [hfac, hq, hp]

/-- Monotonicity of `3.375 - 6.75 d + 7.71 d²` on `(-∞, 0.2616]`. -/
lemma q_neg_mono {d dm : ℝ} (hdm : d ≤ dm) (hdm_hi : dm ≤ 0.2616) :
    3.375 - 6.75 * dm + 7.71 * dm ^ 2 ≤ 3.375 - 6.75 * d + 7.71 * d ^ 2 := by
  have hfac : (3.375 - 6.75 * d + 7.71 * d ^ 2) - (3.375 - 6.75 * dm + 7.71 * dm ^ 2) =
      (dm - d) * (6.75 - 7.71 * (d + dm)) := by ring
  have hnn : 0 ≤ (dm - d) * (6.75 - 7.71 * (d + dm)) :=
    mul_nonneg (by linarith only [hdm]) (by linarith only [hdm, hdm_hi])
  linarith only [hfac, hnn]

/-! ### Uniform polynomial `κ² E` bounds -/

/-- For `φ ∈ [0, 1/3]` and `d ∈ [0, 0.1744]`,
`(2/3 + (1 - φ) d / 2)² (1 + 3 φ²) (27/8 + (27/16) d + 2.915 d²) ≤ 2 + 4 d`. -/
theorem poly_k1E_pos {phi d : ℝ} (hphi0 : 0 ≤ phi) (hphi1 : phi ≤ 1 / 3)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 0.1744) :
    (2 / 3 + (1 - phi) * d / 2) ^ 2 * (1 + 3 * phi ^ 2) *
      (27 / 8 + 27 / 16 * d + 2.915 * d ^ 2) ≤ 2 + 4 * d := by
  have hc0 : (4 / 9) * (1 + 3 * phi ^ 2) ≤ 16 / 27 := by nlinarith only [hphi0, hphi1]
  have hc1 : (2 / 3) * (1 - phi) * (1 + 3 * phi ^ 2) ≤ 2 / 3 := by
    have hfac : 1 - (1 - phi) * (1 + 3 * phi ^ 2) =
        phi * ((1 - 3 / 2 * phi) ^ 2 + 3 / 4 * phi ^ 2) := by ring
    have hnn : 0 ≤ phi * ((1 - 3 / 2 * phi) ^ 2 + 3 / 4 * phi ^ 2) := by positivity
    linarith only [hfac, hnn]
  have hc2 : (1 / 4) * (1 - phi) ^ 2 * (1 + 3 * phi ^ 2) ≤ 1 / 4 := by
    have hfac : 1 - (1 - phi) ^ 2 * (1 + 3 * phi ^ 2) =
        phi * (2 - 4 * phi + 6 * phi ^ 2 - 3 * phi ^ 3) := by ring
    have hinner : 0 ≤ 2 - 4 * phi + 6 * phi ^ 2 - 3 * phi ^ 3 := by
      have hp3 : phi ^ 3 ≤ phi ^ 2 := by nlinarith only [hphi0, hphi1, sq_nonneg phi]
      nlinarith only [hphi0, hphi1, hp3]
    have hnn : 0 ≤ phi * (2 - 4 * phi + 6 * phi ^ 2 - 3 * phi ^ 3) := mul_nonneg hphi0 hinner
    linarith only [hfac, hnn]
  have h1 : (2 / 3 + (1 - phi) * d / 2) ^ 2 * (1 + 3 * phi ^ 2) ≤
      16 / 27 + 2 / 3 * d + 1 / 4 * d ^ 2 := by
    have hexp : (2 / 3 + (1 - phi) * d / 2) ^ 2 * (1 + 3 * phi ^ 2) =
        (4 / 9) * (1 + 3 * phi ^ 2) +
        ((2 / 3) * (1 - phi) * (1 + 3 * phi ^ 2)) * d +
        ((1 / 4) * (1 - phi) ^ 2 * (1 + 3 * phi ^ 2)) * d ^ 2 := by ring
    rw [hexp]
    nlinarith only [hc0, hc1, hc2, hd0, sq_nonneg d]
  have hfac_pos : 0 ≤ 27 / 8 + 27 / 16 * d + 2.915 * d ^ 2 := by positivity
  have h2 : (2 / 3 + (1 - phi) * d / 2) ^ 2 * (1 + 3 * phi ^ 2) *
      (27 / 8 + 27 / 16 * d + 2.915 * d ^ 2) ≤
      (16 / 27 + 2 / 3 * d + 1 / 4 * d ^ 2) * (27 / 8 + 27 / 16 * d + 2.915 * d ^ 2) :=
    mul_le_mul_of_nonneg_right h1 hfac_pos
  have h3 : (16 / 27 + 2 / 3 * d + 1 / 4 * d ^ 2) * (27 / 8 + 27 / 16 * d + 2.915 * d ^ 2) ≤
      2 + 4 * d := by
    have hd2 : d ^ 2 ≤ 0.1744 * d := by nlinarith only [hd0, hd1]
    have hd3 : d ^ 3 ≤ 0.1744 ^ 2 * d := by nlinarith only [hd0, hd1, hd2]
    have hd4 : d ^ 4 ≤ 0.1744 ^ 3 * d := by nlinarith only [hd0, hd1, hd3, sq_nonneg d]
    have hexp : (16 / 27 + 2 / 3 * d + 1 / 4 * d ^ 2) * (27 / 8 + 27 / 16 * d + 2.915 * d ^ 2) =
        2 + (13 / 4) * d + (79837 / 21600) * d ^ 2 + (11353 / 4800) * d ^ 3 +
        (583 / 800) * d ^ 4 := by ring
    linarith only [hexp, hd2, hd3, hd4, hd0]
  linarith only [h2, h3]

/-- For `φ ∈ [-1/3, 0]` and `d ∈ [0, 0.2616]`,
`(2/3 + φ d)² (1 + 3 φ²) (27/8 + 2.915 d²) ≤ 2 + 4.2 φ d`. -/
theorem poly_k2E_neg {phi d : ℝ} (hphi_lo : -1 / 3 ≤ phi) (hphi_hi : phi ≤ 0)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 0.2616) :
    (2 / 3 + phi * d) ^ 2 * (1 + 3 * phi ^ 2) * (27 / 8 + 2.915 * d ^ 2) ≤
      2 + 4.2 * phi * d := by
  let t : ℝ := -phi
  have ht0 : 0 ≤ t := by dsimp [t]; linarith only [hphi_hi]
  have ht1 : t ≤ 1 / 3 := by dsimp [t]; linarith only [hphi_lo]
  have hphi_eq : phi = -t := by dsimp [t]; ring
  rw [hphi_eq]
  have hs2_sq : (2 / 3 + -t * d) ^ 2 ≤ 4 / 9 := by
    have hlo : 0 ≤ 2 / 3 - t * d := by nlinarith only [ht0, ht1, hd0, hd1]
    have hhi : 2 / 3 + -t * d ≤ 2 / 3 := by nlinarith only [ht0, hd0]
    nlinarith only [hlo, hhi]
  have hsh_hi : 1 + 3 * (-t) ^ 2 ≤ 4 / 3 := by nlinarith only [ht0, ht1]
  have hdrop : (2 / 3 + -t * d) ^ 2 * (1 + 3 * (-t) ^ 2) * (2.915 * d ^ 2) ≤
      (4 / 9) * (4 / 3) * (2.915 * d ^ 2) := by
    have h1 : (2 / 3 + -t * d) ^ 2 * (1 + 3 * (-t) ^ 2) ≤ (4 / 9) * (4 / 3) :=
      mul_le_mul hs2_sq hsh_hi (by positivity) (by norm_num)
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hquad_d : (27 / 8) * (1 + 3 * (-t) ^ 2) * t ^ 2 * d ^ 2 ≤ (1 / 2) * d ^ 2 := by
    have ht2 : t ^ 2 ≤ 1 / 9 := by nlinarith only [ht0, ht1]
    have h1 : (27 / 8) * (1 + 3 * (-t) ^ 2) * t ^ 2 ≤ 1 / 2 := by nlinarith only [hsh_hi, ht2, sq_nonneg t]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg d)
  let u : ℝ := 1 / 3 - t
  have hu0 : 0 ≤ u := by dsimp [u]; linarith only [ht1]
  have hu1 : u ≤ 1 / 3 := by dsimp [u]; linarith only [ht0]
  have hcore : 0 ≤ (1 / 2) * (1 - 9 * t ^ 2) + (0.3 + 13.5 * t ^ 2) * t * d - 2.228 * d ^ 2 := by
    have hexp : (1 / 2) * (1 - 9 * t ^ 2) + (0.3 + 13.5 * t ^ 2) * t * d - 2.228 * d ^ 2 =
        (3 / 2) * u * (1 - 3 * u) + u * (1.5 - 4.8 * d) +
        13.5 * u ^ 2 * (1 - u) * d + d * (0.6 - 2.228 * d) := by
      dsimp [u]; ring
    rw [hexp]
    have t1 : 0 ≤ (3 / 2) * u * (1 - 3 * u) := by nlinarith only [hu0, hu1]
    have t2 : 0 ≤ u * (1.5 - 4.8 * d) := mul_nonneg hu0 (by linarith only [hd1])
    have t3 : 0 ≤ 13.5 * u ^ 2 * (1 - u) * d :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith only [hu1])) hd0
    have t4 : 0 ≤ d * (0.6 - 2.228 * d) := mul_nonneg hd0 (by linarith only [hd1])
    linarith only [t1, t2, t3, t4]
  have hmain : (2 + 4.2 * -t * d) -
      ((2 / 3 + -t * d) ^ 2 * (1 + 3 * (-t) ^ 2) * (27 / 8) +
        (4 / 9) * (4 / 3) * (2.915 * d ^ 2)) ≥
      (1 / 2) * (1 - 9 * t ^ 2) + (0.3 + 13.5 * t ^ 2) * t * d - 2.228 * d ^ 2 := by
    have heq : (2 + 4.2 * -t * d) -
        ((2 / 3 + -t * d) ^ 2 * (1 + 3 * (-t) ^ 2) * (27 / 8) +
          (4 / 9) * (4 / 3) * (2.915 * d ^ 2)) -
        ((1 / 2) * (1 - 9 * t ^ 2) + (0.3 + 13.5 * t ^ 2) * t * d - 2.228 * d ^ 2) =
        ((1 / 2) * d ^ 2 - (27 / 8) * (1 + 3 * (-t) ^ 2) * t ^ 2 * d ^ 2) +
        (2.228 - 1 / 2 - (4 / 9) * (4 / 3) * 2.915) * d ^ 2 := by ring
    nlinarith only [heq, hquad_d, sq_nonneg d]
  have hsplit : (2 / 3 + -t * d) ^ 2 * (1 + 3 * (-t) ^ 2) * (27 / 8 + 2.915 * d ^ 2) =
      (2 / 3 + -t * d) ^ 2 * (1 + 3 * (-t) ^ 2) * (27 / 8) +
      (2 / 3 + -t * d) ^ 2 * (1 + 3 * (-t) ^ 2) * (2.915 * d ^ 2) := by ring
  linarith only [hsplit, hdrop, hmain, hcore]

/-- For `φ ∈ [-1/3, 0]` and `d ∈ [0, 0.2616]`,
`(2/3 + (1 - φ) d / 2)² (1 + 3 φ²) (27/8 + 2.915 d²) ≤ 2 + 5.3 d`. -/
theorem poly_k1E_neg {phi d : ℝ} (hphi_lo : -1 / 3 ≤ phi) (hphi_hi : phi ≤ 0)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 0.2616) :
    (2 / 3 + (1 - phi) * d / 2) ^ 2 * (1 + 3 * phi ^ 2) * (27 / 8 + 2.915 * d ^ 2) ≤
      2 + 5.3 * d := by
  have hs1 : (2 / 3 + (1 - phi) * d / 2) ^ 2 ≤ (2 / 3 * (1 + d)) ^ 2 := by
    have h0 : 0 ≤ 2 / 3 + (1 - phi) * d / 2 := by nlinarith only [hphi_hi, hd0]
    have hle : 2 / 3 + (1 - phi) * d / 2 ≤ 2 / 3 * (1 + d) := by nlinarith only [hphi_lo, hd0]
    nlinarith only [h0, hle]
  have hsh : 1 + 3 * phi ^ 2 ≤ 4 / 3 := by nlinarith only [hphi_lo, hphi_hi]
  have hmul : (2 / 3 + (1 - phi) * d / 2) ^ 2 * (1 + 3 * phi ^ 2) ≤
      (2 / 3 * (1 + d)) ^ 2 * (4 / 3) :=
    mul_le_mul hs1 hsh (by positivity) (by positivity)
  have h1 : (2 / 3 + (1 - phi) * d / 2) ^ 2 * (1 + 3 * phi ^ 2) * (27 / 8 + 2.915 * d ^ 2) ≤
      (2 / 3 * (1 + d)) ^ 2 * (4 / 3) * (27 / 8 + 2.915 * d ^ 2) :=
    mul_le_mul_of_nonneg_right hmul (by positivity)
  have hd2 : d ^ 2 ≤ 0.2616 * d := by nlinarith only [hd0, hd1]
  have hd3 : d ^ 3 ≤ 0.2616 ^ 2 * d := by nlinarith only [hd0, hd1, hd2]
  have hd4 : d ^ 4 ≤ 0.2616 ^ 3 * d := by nlinarith only [hd0, hd1, hd3, sq_nonneg d]
  have h2 : (2 / 3 * (1 + d)) ^ 2 * (4 / 3) * (27 / 8 + 2.915 * d ^ 2) ≤ 2 + 5.3 * d := by
    have hexp : (2 / 3 * (1 + d)) ^ 2 * (4 / 3) * (27 / 8 + 2.915 * d ^ 2) =
        2 + 4 * d + (2516 / 675) * d ^ 2 + (2332 / 675) * d ^ 3 +
        (1166 / 675) * d ^ 4 := by ring
    linarith only [hexp, hd2, hd3, hd4, hd0]
  linarith only [h1, h2]

end

end CheeseCutM
