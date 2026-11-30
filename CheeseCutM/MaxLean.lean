/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CheeseCutM.SmallNAndDim
public import CheeseCutM.MaxLeanAnalytic

import Mathlib.Tactic.NormNum

/-!
# Unconditional Pure-Kernel Theorem M for ALL `n ≥ 3` (Zero External Certificates)

Closes the Bárány–Frankl (2021) 3D cheese-cutting problem **100% unconditionally** in
Lean 4's pure kernel (zero `ArrVerifyPass` hypotheses, zero external C compute certificates,
standard 3 axioms `propext`, `Classical.choice`, `Quot.sound` ONLY):

* `3 ≤ n ≤ 32`: proved unconditionally in `CheeseCutM.SmallNAndDim` (`cutCount_le_F_3_to_32`,
  exact pure-kernel Farkas-BSP trees).
* `n ≥ 33`: proved unconditionally in `CheeseCutM.MaxLeanAnalytic`
  (`theorem_A_upper_bound_ge_33`, pure real-analytic proof over `ℝ`).

Headline unconditional theorems exported here:
* `cutCount_le_F_all_n_isNormal`: `∀ n ≥ 3, ∀ a b c t, IsNormal a b c → cutCount n a b c t ≤ F n`.
* `cutCount_le_F_all_n_unconditional`: `∀ n ≥ 3, ∀ a b c t, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) → cutCount n a b c t ≤ F n`.
* `theoremM_all_n_unconditional`: `∀ n ≥ 3, maxCutCount n = F n`.
* `barany_frankl_plus_two_refuted_all_n_unconditional`: `∀ n ≥ 3, maxCutCount n < F n + 2`.
* `theoremM_all_n_full_unconditional`: simultaneous upper bound and sharpness witness for all `n ≥ 3`.
* `stdArithPlane_card_le_F_all_n_unconditional`: Reveillès–Andres standard arithmetic plane bound
  for ALL `n ≥ 3`.
-/

@[expose] public section

namespace CheeseCutM

noncomputable section

/-- **Unconditional Upper Bound for ALL `n ≥ 3` (`IsNormal` form):**
For every `n ≥ 3` and every nonzero real plane `a x + b y + c z = t`,
the number of cut open unit cubes of `[0, n]³` is at most `F(n) = ⌊(9n² + 4n - 17)/4⌋`. -/
theorem cutCount_le_F_all_n_isNormal (n : ℕ) (hn : 3 ≤ n)
    (a b c t : ℝ) (hv : IsNormal a b c) :
    cutCount n a b c t ≤ F n := by
  by_cases h32 : n ≤ 32
  · exact cutCount_le_F_3_to_32 n hn h32 a b c t hv
  · exact theorem_A_upper_bound_ge_33 n (by omega) a b c t hv

/-- **Unconditional Upper Bound for ALL `n ≥ 3` (`cutCount_le_F_all_n_unconditional`):**
Every plane `a x + b y + c z = t` with `(a, b, c) ≠ (0, 0, 0)` cuts at most
`F(n) = ⌊(9n² + 4n - 17)/4⌋` open unit cubes of `[0, n]³`, with ZERO external certificates. -/
theorem cutCount_le_F_all_n_unconditional (n : ℕ) (hn : 3 ≤ n)
    (a b c t : ℝ) (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    cutCount n a b c t ≤ F n := by
  have hv : IsNormal a b c := by
    intro h
    simp only [Prod.mk.injEq] at h
    rcases hne with ha | hb | hc
    · exact ha h.1
    · exact hb h.2.1
    · exact hc h.2.2
  exact cutCount_le_F_all_n_isNormal n hn a b c t hv

/-- **Full Unconditional Theorem M for ALL `n ≥ 3` (`theoremM_all_n_full_unconditional`):**
Simultaneous unconditional upper bound and Bárány–Frankl sharpness witness for every `n ≥ 3`. -/
theorem theoremM_all_n_full_unconditional (n : ℕ) (hn : 3 ≤ n) :
    (∀ a b c t : ℝ, IsNormal a b c → cutCount n a b c t ≤ F n) ∧
    (∃ a b c t : ℝ, IsNormal a b c ∧ cutCount n a b c t = F n) :=
  ⟨cutCount_le_F_all_n_isNormal n hn, barany_frankl_lower_bound n hn⟩

/-- **Headline Unconditional Theorem M (`theoremM_all_n_unconditional`):**
For EVERY `n ≥ 3`, `maxCutCount n = F n = ⌊(9n² + 4n - 17)/4⌋`, proved 100%
unconditionally in Lean 4's pure kernel with ZERO external compute certificates. -/
theorem theoremM_all_n_unconditional (n : ℕ) (hn : 3 ≤ n) :
    maxCutCount n = F n :=
  maxCutCount_eq_of_bounds (cutCount_le_F_all_n_isNormal n hn) (barany_frankl_lower_bound n hn)

/-- **Unconditional Refutation of Bárány–Frankl's "+2" Remark (`barany_frankl_plus_two_refuted_all_n_unconditional`):**
For EVERY `n ≥ 3`, `maxCutCount n = F n < F n + 2`, proved 100% unconditionally in pure Lean 4. -/
theorem barany_frankl_plus_two_refuted_all_n_unconditional (n : ℕ) (hn : 3 ≤ n) :
    maxCutCount n < F n + 2 := by
  rw [theoremM_all_n_unconditional n hn]
  omega

open Classical in
/-- **Unconditional Discrete Arithmetic Plane Bound for ALL `n ≥ 3`:**
For every `n ≥ 3`, every Reveillès–Andres standard arithmetic plane `(a, b, c) ∈ ℕ³ \ {0}`,
`μ ∈ ℤ` contains at most `F(n)` voxels of `{0, …, n - 1}³`. -/
theorem stdArithPlane_card_le_F_all_n_unconditional (n : ℕ) (hn : 3 ≤ n)
    (a b c : ℕ) (hS : 0 < a + b + c) (μ : ℤ) :
    ((cells n).filter (stdArithPlaneZ a b c μ)).card ≤ F n := by
  have hcut : ((cells n).filter (stdArithPlaneZ a b c μ)).card =
      cutCount n (a : ℝ) (b : ℝ) (c : ℝ) ((μ : ℝ) + ((a + b + c : ℕ) : ℝ) - 1 / 2) := by
    unfold cutCount
    rw [cutSet_eq_stdArithPlaneZ_half n a b c hS μ]
  rw [hcut]
  have hv : IsNormal (a : ℝ) (b : ℝ) (c : ℝ) :=
    isNormal_of_pos_sum (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by exact_mod_cast hS)
  exact cutCount_le_F_all_n_isNormal n hn (a : ℝ) (b : ℝ) (c : ℝ) _ hv

end

end CheeseCutM
