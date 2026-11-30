/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CheeseCutM.MaxLeanAlg

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Case I & Tangent Remainder Estimates for Unconditional Theorem A (`n ≥ 33`)

Proves the universal parity threshold `ge_D_of_psi_gt_one_univ`, the three `(S1)` lower
bounds (`S1_lower_bounds`), Case I (`caseI_ge_33`), and the exact third-order tangent
bounds for `Q` and `E` (`Q_E_tangent_bounds`) for all `n ≥ 33`.
-/

@[expose] public section

namespace CheeseCutM

noncomputable section

/-! ### Universal parity threshold and `(S1)` / `(S2)` identities -/

/-- Universal parity ceiling `π_max(n) = 3 - [Even (n - 1) ? 1 : 2]`. -/
def piMax (n : ℕ) : ℝ :=
  3 - if Even ((n : ℤ) - 1) then (1 : ℝ) else 2

/-- Universal parity threshold: if `Psi - π_max(n) ≤ 4(V - T*(n))` with `1 < Psi`,
then `D(n) ≤ V`. Unlike `ge_D_of_psi_gt_one`, this does not depend on `(M₁, M₂, M₃)`
and therefore allows convex combinations across different shifts. -/
lemma ge_D_of_psi_gt_one_univ {n V : ℕ} (hn : 3 ≤ n) (Psi : ℝ)
    (hPsi : 1 < Psi) (hV : Psi - piMax n ≤ 4 * ((V : ℝ) - (Tstar n : ℝ))) :
    D n ≤ V := by
  rw [D_eq_Tstar n hn]
  unfold piMax at hV
  by_cases hev : Even n
  · rw [ite_eq_left hev]
    have hodd : ¬Even ((n : ℤ) - 1) := by rcases hev with ⟨k, rfl⟩; rintro ⟨r, hr⟩; omega
    rw [ite_eq_right hodd] at hV
    have hlt : (Tstar n : ℝ) < (V : ℝ) := by linarith only [hPsi, hV]
    have hlt' : Tstar n < V := by exact_mod_cast hlt
    omega
  · rw [ite_eq_right hev]
    have hev_h : Even ((n : ℤ) - 1) := by
      rcases Nat.not_even_iff_odd.1 hev with ⟨k, rfl⟩
      exact ⟨(k : ℤ), by push_cast; ring⟩
    rw [ite_eq_left hev_h] at hV
    have hlt : (Tstar n : ℝ) < (V : ℝ) + 1 := by linarith only [hPsi, hV]
    have hlt' : Tstar n < V + 1 := by exact_mod_cast hlt
    omega

lemma pi_le_piMax (n : ℕ) (M₁ M₂ M₃ : ℤ) :
    (((if Even M₁ then (1 : ℤ) else 0) + (if Even M₂ then (1 : ℤ) else 0) +
      (if Even M₃ then (1 : ℤ) else 0) -
      (if Even ((n : ℤ) - 1) then (1 : ℤ) else 2) : ℤ) : ℝ) ≤ piMax n := by
  unfold piMax
  have h1 : (if Even M₁ then (1 : ℤ) else 0) + (if Even M₂ then (1 : ℤ) else 0) +
      (if Even M₃ then (1 : ℤ) else 0) ≤ 3 := by split_ifs <;> omega
  have h1r : (((if Even M₁ then (1 : ℤ) else 0) + (if Even M₂ then (1 : ℤ) else 0) +
      (if Even M₃ then (1 : ℤ) else 0) : ℤ) : ℝ) ≤ 3 := by exact_mod_cast h1
  by_cases hev : Even ((n : ℤ) - 1)
  · rw [ite_eq_left hev, ite_eq_left hev]; push_cast at h1r ⊢; linarith only [h1r]
  · rw [ite_eq_right hev, ite_eq_right hev]; push_cast at h1r ⊢; linarith only [h1r]

lemma gamma_over_s_33 (n : ℕ) (hn : 1 ≤ n) (s : ℝ) (hs : 0 < s) :
    2 * (2 * ((n - 1 : ℕ) : ℝ) * s - (n : ℝ)) / s =
      ((n : ℝ) - 4) + 3 * (n : ℝ) * (s - 2 / 3) / s := by
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn]; simp
  rw [hcast]
  field_simp [ne_of_gt hs]
  ring

/-- Universal `(S1)` lower bound on `4(B₁ + B₂ + B₃ - T*(n))` shifting component `k ∈ {1, 2, 3}`. -/
lemma S1_lower_bounds {n B1v B2v B3v : ℕ} (hn : 3 ≤ n)
    {j1 j2 j3 : ℤ} {g1 g2 g3 Gamma1 Gamma2 Gamma3 eps1 eps2 eps3 z1 z2 z3 Q : ℝ}
    (hJ1_ge : 1 ≤ (n : ℤ) - 4 + j1) (hJ2_ge : 1 ≤ (n : ℤ) - 4 + j2)
    (hJ3_ge : 1 ≤ (n : ℤ) - 4 + j3)
    (hB1_T : T2 ((n : ℤ) - 4 + j1) ≤ B1v) (hB2_T : T2 ((n : ℤ) - 4 + j2) ≤ B2v)
    (hB3_T : T2 ((n : ℤ) - 4 + j3) ≤ B3v)
    (hB1_Q : (T2 ((n : ℤ) - 4 + j1 + 1) : ℝ) - (z1 + 2) ^ 2 / 4 ≤ (B1v : ℝ))
    (hB2_Q : (T2 ((n : ℤ) - 4 + j2 + 1) : ℝ) - (z2 + 2) ^ 2 / 4 ≤ (B2v : ℝ))
    (hB3_Q : (T2 ((n : ℤ) - 4 + j3 + 1) : ℝ) - (z3 + 2) ^ 2 / 4 ≤ (B3v : ℝ))
    (hj1 : (j1 : ℝ) = g1 + eps1) (hj2 : (j2 : ℝ) = g2 + eps2) (hj3 : (j3 : ℝ) = g3 + eps3)
    (hA3 : 2 * ((n : ℝ) - 3) * ((j1 + j2 + j3 : ℤ) : ℝ) +
        ((j1 : ℝ) ^ 2 + (j2 : ℝ) ^ 2 + (j3 : ℝ) ^ 2) =
      Q + 2 * ((Gamma1 + 1) * eps1 + (Gamma2 + 1) * eps2 + (Gamma3 + 1) * eps3) +
        (eps1 ^ 2 + eps2 ^ 2 + eps3 ^ 2)) :
    let V : ℝ := 4 * (((B1v + B2v + B3v : ℕ) : ℝ) - (Tstar n : ℝ))
    let lin : ℝ := 2 * ((Gamma1 + 1) * eps1 + (Gamma2 + 1) * eps2 + (Gamma3 + 1) * eps3) +
        (eps1 ^ 2 + eps2 ^ 2 + eps3 ^ 2)
    (Q + 2 * g1 - 4 + lin + 2 * eps1 - z1 ^ 2 - 4 * z1 - piMax n ≤ V) ∧
    (Q + 2 * g2 - 4 + lin + 2 * eps2 - z2 ^ 2 - 4 * z2 - piMax n ≤ V) ∧
    (Q + 2 * g3 - 4 + lin + 2 * eps3 - z3 ^ 2 - 4 * z3 - piMax n ≤ V) := by
  intro V lin
  set J1 : ℤ := (n : ℤ) - 4 + j1
  set J2 : ℤ := (n : ℤ) - 4 + j2
  set J3 : ℤ := (n : ℤ) - 4 + j3
  have hB1_Tr : (T2 J1 : ℝ) ≤ (B1v : ℝ) := by exact_mod_cast hB1_T
  have hB2_Tr : (T2 J2 : ℝ) ≤ (B2v : ℝ) := by exact_mod_cast hB2_T
  have hB3_Tr : (T2 J3 : ℝ) ≤ (B3v : ℝ) := by exact_mod_cast hB3_T
  refine ⟨?_, ?_, ?_⟩
  · have hA0 := identity_A0 n hn (j1 + 1) j2 j3 (by omega) (by omega) (by omega)
    dsimp only at hA0
    have e1 : (n : ℤ) - 1 - 3 + (j1 + 1) = J1 + 1 := by dsimp [J1]; omega
    have e2 : (n : ℤ) - 1 - 3 + j2 = J2 := by dsimp [J2]; omega
    have e3 : (n : ℤ) - 1 - 3 + j3 = J3 := by dsimp [J3]; omega
    rw [e1, e2, e3] at hA0
    have hA0r := congrArg (Int.cast (R := ℝ)) hA0
    have hpi := pi_le_piMax n (J1 + 1) J2 J3
    push_cast at hA0r hA3 hpi ⊢
    dsimp [V, lin]; push_cast
    have hr1 : 2 * ((n : ℝ) - 1 - 2) * ((j1 : ℝ) + 1 + (j2 : ℝ) + (j3 : ℝ) - 1) +
        (((j1 : ℝ) + 1) ^ 2 + (j2 : ℝ) ^ 2 + (j3 : ℝ) ^ 2) - 1 =
        (2 * ((n : ℝ) - 3) * ((j1 : ℝ) + (j2 : ℝ) + (j3 : ℝ)) +
          ((j1 : ℝ) ^ 2 + (j2 : ℝ) ^ 2 + (j3 : ℝ) ^ 2)) + 2 * (j1 : ℝ) := by ring
    have hz1 : (z1 + 2) ^ 2 = z1 ^ 2 + 4 * z1 + 4 := by ring
    linarith only [hA0r, hA3, hr1, hz1, hj1, hpi, hB1_Q, hB2_Tr, hB3_Tr]
  · have hA0 := identity_A0 n hn j1 (j2 + 1) j3 (by omega) (by omega) (by omega)
    dsimp only at hA0
    have e1 : (n : ℤ) - 1 - 3 + j1 = J1 := by dsimp [J1]; omega
    have e2 : (n : ℤ) - 1 - 3 + (j2 + 1) = J2 + 1 := by dsimp [J2]; omega
    have e3 : (n : ℤ) - 1 - 3 + j3 = J3 := by dsimp [J3]; omega
    rw [e1, e2, e3] at hA0
    have hA0r := congrArg (Int.cast (R := ℝ)) hA0
    have hpi := pi_le_piMax n J1 (J2 + 1) J3
    push_cast at hA0r hA3 hpi ⊢
    dsimp [V, lin]; push_cast
    have hr2 : 2 * ((n : ℝ) - 1 - 2) * ((j1 : ℝ) + ((j2 : ℝ) + 1) + (j3 : ℝ) - 1) +
        ((j1 : ℝ) ^ 2 + ((j2 : ℝ) + 1) ^ 2 + (j3 : ℝ) ^ 2) - 1 =
        (2 * ((n : ℝ) - 3) * ((j1 : ℝ) + (j2 : ℝ) + (j3 : ℝ)) +
          ((j1 : ℝ) ^ 2 + (j2 : ℝ) ^ 2 + (j3 : ℝ) ^ 2)) + 2 * (j2 : ℝ) := by ring
    have hz2 : (z2 + 2) ^ 2 = z2 ^ 2 + 4 * z2 + 4 := by ring
    linarith only [hA0r, hA3, hr2, hz2, hj2, hpi, hB1_Tr, hB2_Q, hB3_Tr]
  · have hA0 := identity_A0 n hn j1 j2 (j3 + 1) (by omega) (by omega) (by omega)
    dsimp only at hA0
    have e1 : (n : ℤ) - 1 - 3 + j1 = J1 := by dsimp [J1]; omega
    have e2 : (n : ℤ) - 1 - 3 + j2 = J2 := by dsimp [J2]; omega
    have e3 : (n : ℤ) - 1 - 3 + (j3 + 1) = J3 + 1 := by dsimp [J3]; omega
    rw [e1, e2, e3] at hA0
    have hA0r := congrArg (Int.cast (R := ℝ)) hA0
    have hpi := pi_le_piMax n J1 J2 (J3 + 1)
    push_cast at hA0r hA3 hpi ⊢
    dsimp [V, lin]; push_cast
    have hr3 : 2 * ((n : ℝ) - 1 - 2) * ((j1 : ℝ) + (j2 : ℝ) + ((j3 : ℝ) + 1) - 1) +
        ((j1 : ℝ) ^ 2 + (j2 : ℝ) ^ 2 + ((j3 : ℝ) + 1) ^ 2) - 1 =
        (2 * ((n : ℝ) - 3) * ((j1 : ℝ) + (j2 : ℝ) + (j3 : ℝ)) +
          ((j1 : ℝ) ^ 2 + (j2 : ℝ) ^ 2 + (j3 : ℝ) ^ 2)) + 2 * (j3 : ℝ) := by ring
    have hz3 : (z3 + 2) ^ 2 = z3 ^ 2 + 4 * z3 + 4 := by ring
    linarith only [hA0r, hA3, hr3, hz3, hj3, hpi, hB1_Tr, hB2_Tr, hB3_Q]

/-! ### Case I (`N ≥ 1`) for all `n ≥ 33` -/

lemma caseI_ge_33 {n : ℕ} (hn : 33 ≤ n) {u w : ℝ}
    (hu : 0 < u) (hw : 0 < w) (hr_lt : rad n < 0.0872) (hcone : u + 2 * w ≤ 3 * rad n)
    {g1 g3 : ℝ} {j1 j2 j3 : ℤ}
    (hg1_def : g1 = 3 * (n : ℝ) * ((2 * u + w) / 3) / s1 u w)
    (hg3_def : g3 = 3 * (n : ℝ) * (-(u + 2 * w) / 3) / s3 u w)
    (hg1_pos : 0 < g1) (hg3_neg : g3 < 0)
    (hj1_def : j1 = ⌈g1⌉) (hj3_def : j3 = ⌈g3⌉)
    (hJ1_ge : 1 ≤ (n : ℤ) - 4 + j1) (hJ2_ge : 1 ≤ (n : ℤ) - 4 + j2)
    (hJ3_ge : 1 ≤ (n : ℤ) - 4 + j3)
    (hN1 : 1 ≤ j1 + j2 + j3) :
    D n ≤ T2 ((n : ℤ) - 4 + j1) + T2 ((n : ℤ) - 4 + j2) + T2 ((n : ℤ) - 4 + j3) ∨
      (Even n ∧ inK ((n - 4) / 2) u w) := by
  set J1 : ℤ := (n : ℤ) - 4 + j1
  set J2 : ℤ := (n : ℤ) - 4 + j2
  set J3 : ℤ := (n : ℤ) - 4 + j3
  have hA0 := identity_A0 n (by omega) j1 j2 j3 (by omega) (by omega) (by omega)
  dsimp only at hA0
  have hJeq1 : (n : ℤ) - 1 - 3 + j1 = J1 := by dsimp [J1]; omega
  have hJeq2 : (n : ℤ) - 1 - 3 + j2 = J2 := by dsimp [J2]; omega
  have hJeq3 : (n : ℤ) - 1 - 3 + j3 = J3 := by dsimp [J3]; omega
  rw [hJeq1, hJeq2, hJeq3] at hA0
  by_cases hN2 : 2 ≤ j1 + j2 + j3
  · left
    have hpi_le : (if Even J1 then (1 : ℤ) else 0) + (if Even J2 then (1 : ℤ) else 0) +
        (if Even J3 then (1 : ℤ) else 0) - (if Even ((n : ℤ) - 1) then (1 : ℤ) else 2) ≤ 2 := by
      split_ifs <;> omega
    have hsq_nn : 0 ≤ j1 ^ 2 + j2 ^ 2 + j3 ^ 2 := by positivity
    have hgt : 4 ≤ 4 * ((T2 J1 : ℤ) + (T2 J2 : ℤ) + (T2 J3 : ℤ) - (Tstar n : ℤ)) := by
      nlinarith only [hA0, hpi_le, hsq_nn, hN2, hn]
    rw [D_eq_Tstar n (by omega)]
    split_ifs <;> omega
  · have hsum_j : j1 + j2 + j3 = 1 := by omega
    by_cases hev : Even n
    · have hodd_h : ¬Even ((n : ℤ) - 1) := by
        rcases hev with ⟨k, rfl⟩; rintro ⟨r, hr⟩; omega
      rw [ite_eq_right hodd_h] at hA0
      have hev_J : ∀ j : ℤ, Even ((n : ℤ) - 4 + j) ↔ Even j := by
        intro j; rcases hev with ⟨k, hk⟩; subst hk
        constructor <;> rintro ⟨r, hr⟩
        · exact ⟨r - (k : ℤ) + 2, by omega⟩
        · exact ⟨r + (k : ℤ) - 2, by omega⟩
      have he1 : (if Even J1 then (1 : ℤ) else 0) = if Even j1 then 1 else 0 := by
        dsimp [J1]; by_cases h : Even j1
        · rw [ite_eq_left ((hev_J j1).2 h), ite_eq_left h]
        · rw [ite_eq_right (fun hh => h ((hev_J j1).1 hh)), ite_eq_right h]
      have he2 : (if Even J2 then (1 : ℤ) else 0) = if Even j2 then 1 else 0 := by
        dsimp [J2]; by_cases h : Even j2
        · rw [ite_eq_left ((hev_J j2).2 h), ite_eq_left h]
        · rw [ite_eq_right (fun hh => h ((hev_J j2).1 hh)), ite_eq_right h]
      have he3 : (if Even J3 then (1 : ℤ) else 0) = if Even j3 then 1 else 0 := by
        dsimp [J3]; by_cases h : Even j3
        · rw [ite_eq_left ((hev_J j3).2 h), ite_eq_left h]
        · rw [ite_eq_right (fun hh => h ((hev_J j3).1 hh)), ite_eq_right h]
      rw [he1, he2, he3] at hA0
      have hnot_all_even : (if Even j1 then (1 : ℤ) else 0) + (if Even j2 then (1 : ℤ) else 0) +
          (if Even j3 then (1 : ℤ) else 0) ≤ 2 := by
        by_cases h1 : Even j1 <;> by_cases h2 : Even j2 <;> by_cases h3 : Even j3
        · rcases h1 with ⟨a, rfl⟩; rcases h2 with ⟨b, rfl⟩; rcases h3 with ⟨c, rfl⟩; omega
        all_goals simp [h1, h2, h3]
      by_cases hsq2 : 2 ≤ j1 ^ 2 + j2 ^ 2 + j3 ^ 2
      · left
        have hpos : 0 < 4 * ((T2 J1 : ℤ) + (T2 J2 : ℤ) + (T2 J3 : ℤ) - (Tstar n : ℤ)) := by
          rw [hsum_j] at hA0; linarith only [hA0, hnot_all_even, hsq2]
        rw [D_eq_Tstar n (by omega), ite_eq_left hev]
        omega
      · right
        refine ⟨hev, ?_⟩
        have hj1_ge : 1 ≤ j1 := by
          have : (0 : ℝ) < (j1 : ℝ) := by rw [hj1_def]; exact lt_of_lt_of_le hg1_pos (Int.le_ceil g1)
          have : (0 : ℤ) < j1 := by exact_mod_cast this
          omega
        have hj3_le : j3 ≤ 0 := by rw [hj3_def]; exact Int.ceil_le.2 (by exact_mod_cast hg3_neg.le)
        have hj1_eq : j1 = 1 := by nlinarith only [hsq2, hj1_ge, sq_nonneg j2, sq_nonneg j3]
        have hj3_eq : j3 = 0 := by nlinarith only [hsq2, hj1_eq, hj3_le, sq_nonneg j2]
        let c : ℕ := (n - 4) / 2
        have hc_eq : (n : ℝ) = 2 * (c : ℝ) + 4 := by
          rcases hev with ⟨m, hm⟩
          have : n = 2 * c + 4 := by dsimp [c]; omega
          exact_mod_cast this
        have hs1_eq : s1 u w = 2 / 3 + (2 * u + w) / 3 := by unfold s1 x1; ring
        have hs3_eq : s3 u w = 2 / 3 - (u + 2 * w) / 3 := by unfold s3 x3; ring
        have hs1_pos : 0 < s1 u w := by linarith only [hs1_eq, hu, hw]
        have hs3_pos : 0 < s3 u w := by linarith only [hs3_eq, hcone, hr_lt]
        have hg1_le1 : g1 ≤ 1 := by
          have hle := Int.le_ceil g1
          rw [← hj1_def] at hle
          have h1r : (j1 : ℝ) = 1 := by exact_mod_cast hj1_eq
          linarith only [hle, h1r]
        have hg3_gt : -1 < g3 := by
          have hlt := Int.ceil_lt_add_one g3
          rw [← hj3_def] at hlt
          have h3r : (j3 : ℝ) = 0 := by exact_mod_cast hj3_eq
          linarith only [hlt, h3r]
        have hK2 : (3 * (c : ℝ) + 5) * u + (6 * (c : ℝ) + 13) * w < 1 := by
          rw [hg3_def, lt_div_iff₀ hs3_pos, hs3_eq, hc_eq] at hg3_gt
          nlinarith only [hg3_gt, hu]
        have hK1 : (3 * (c : ℝ) + 8) * u - (3 * (c : ℝ) + 5) * w < 1 := by
          by_contra hge
          push Not at hge
          have h1 : (n : ℝ) * (u - w) ≥ 2 * x1 u w := by unfold x1; rw [hc_eq]; linarith only [hge]
          have h2 : (n : ℝ) * (2 * u + w) ≤ s1 u w := by
            rw [hg1_def, div_le_iff₀ hs1_pos] at hg1_le1; linarith only [hg1_le1]
          have h3 : 4 * x1 u w ≤ s1 u w := by nlinarith only [h1, h2, hu, hw, hn]
          have hn_r : (33 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have h2uw_le : 33 * (2 * u + w) ≤ s1 u w := by nlinarith only [h2, hn_r, hu, hw]
          have hs1_small : s1 u w < 4 / 5 := by linarith only [h2uw_le, hs1_eq]
          have hx1_s1 : x1 u w = 1 - s1 u w := by unfold s1; ring
          linarith only [h3, hs1_small, hx1_s1]
        exact ⟨hK1, hK2⟩
    · left
      have hev_h : Even ((n : ℤ) - 1) := by
        rcases Nat.not_even_iff_odd.1 hev with ⟨k, rfl⟩
        exact ⟨(k : ℤ), by push_cast; ring⟩
      rw [ite_eq_left hev_h] at hA0
      have hev_J : ∀ j : ℤ, Even ((n : ℤ) - 4 + j) ↔ ¬Even j := by
        intro j; rcases Nat.not_even_iff_odd.1 hev with ⟨k, rfl⟩
        constructor
        · rintro ⟨r, hr⟩ ⟨s, hs⟩; omega
        · intro hne
          have : j % 2 = 1 := by by_contra h0; exact hne ⟨j / 2, by omega⟩
          exact ⟨(k : ℤ) + j / 2 - 1, by omega⟩
      have hodd_sq : ∀ j : ℤ, (if Even ((n : ℤ) - 4 + j) then (1 : ℤ) else 0) ≤ j ^ 2 := by
        intro j
        by_cases h : Even ((n : ℤ) - 4 + j)
        · rw [ite_eq_left h]
          have hne : ¬Even j := (hev_J j).1 h
          have hj0 : j ≠ 0 := fun h0 => hne (by rw [h0]; exact ⟨0, rfl⟩)
          have hcase : j ≤ -1 ∨ 1 ≤ j := by omega
          rcases hcase with hle | hge
          · nlinarith only [hle]
          · nlinarith only [hge]
        · rw [ite_eq_right h]; positivity
      have h1 := hodd_sq j1
      have h2 := hodd_sq j2
      have h3 := hodd_sq j3
      have hnn : 0 ≤ 4 * ((T2 J1 : ℤ) + (T2 J2 : ℤ) + (T2 J3 : ℤ) - (Tstar n : ℤ)) := by
        dsimp [J1, J2, J3] at hA0
        rw [hsum_j] at hA0
        linarith only [hA0, h1, h2, h3]
      rw [D_eq_Tstar n (by omega), ite_eq_right hev]
      omega

/-! ### Exact tangent bounds for `Q`, `E`, and `κ² E` on the `n ≥ 33` cone -/

lemma Q_E_tangent_bounds {n : ℕ} (hn : 33 ≤ n)
    {u w eta1 eta2 eta3 d2 X phi sh E Q : ℝ}
    (hs1_eta : s1 u w = 2 / 3 + eta1) (hs2_eta : s2 u w = 2 / 3 + eta2)
    (hs3_eta : s3 u w = 2 / 3 + eta3)
    (hs1_pos : 0 < s1 u w) (hs2_pos : 0 < s2 u w) (hs3_pos : 0 < s3 u w)
    (hs1_hi : s1 u w ≤ 0.8411) (hs3_lo : 0.5794 ≤ s3 u w)
    (hs3_lt_s2 : s3 u w < s2 u w) (hs2_lt_s1 : s2 u w < s1 u w)
    (heta3_lo : -0.0872 ≤ eta3)
    (hd2_pos : 0 < d2) (hX_def : X = (n : ℝ) * d2)
    (hphi_lo : -1 / 3 ≤ phi) (hphi_hi : phi ≤ 1 / 3)
    (hsh_def : sh = 1 + 3 * phi ^ 2)
    (hpow2 : eta1 ^ 2 + eta2 ^ 2 + eta3 ^ 2 = sh * d2 ^ 2 / 2)
    (hpow3 : eta1 ^ 3 + eta2 ^ 3 + eta3 ^ 3 = -(3 / 4) * phi * (1 - phi ^ 2) * d2 ^ 3)
    (hpow4 : eta1 ^ 4 + eta2 ^ 4 + eta3 ^ 4 = sh ^ 2 * d2 ^ 4 / 8)
    (hE_eq : E = (9 * (n : ℝ) / 2) *
        (eta1 ^ 2 / s1 u w + eta2 ^ 2 / s2 u w + eta3 ^ 2 / s3 u w))
    (hQ_eq : Q = 9 * (n : ℝ) ^ 2 *
        (eta1 ^ 2 * ((1 - s1 u w) / s1 u w ^ 2) +
         eta2 ^ 2 * ((1 - s2 u w) / s2 u w ^ 2) +
         eta3 ^ 2 * ((1 - s3 u w) / s3 u w ^ 2)) + 6 * E) :
    (0 ≤ phi →
      3.375 * sh * X ^ 2 + 6 * E ≤ Q ∧
      E ≤ (27 / 8 + 27 / 16 * d2 + 2.915 * d2 ^ 2) * sh * X ^ 2 / (n : ℝ)) ∧
    (phi < 0 →
      (3.375 - 6.75 * d2 + 7.71 * d2 ^ 2) * sh * X ^ 2 + 6 * E ≤ Q ∧
      E ≤ (27 / 8 + 2.915 * d2 ^ 2) * sh * X ^ 2 / (n : ℝ)) := by
  have hn_r : (33 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn_r]
  have hsh_lo : 1 ≤ sh := by rw [hsh_def]; nlinarith only [sq_nonneg phi]
  have hsh_hi : sh ≤ 4 / 3 := by rw [hsh_def]; nlinarith only [hphi_lo, hphi_hi]
  -- Exact Q expansion via `one_sub_div_sq_ident`
  have hQ1 := one_sub_div_sq_ident (ne_of_gt hs1_pos) hs1_eta
  have hQ2 := one_sub_div_sq_ident (ne_of_gt hs2_pos) hs2_eta
  have hQ3 := one_sub_div_sq_ident (ne_of_gt hs3_pos) hs3_eta
  have heta2_lo : -0.0872 ≤ eta2 := by linarith only [hs3_eta, hs2_eta, hs3_lt_s2, heta3_lo]
  have heta1_lo : -0.0872 ≤ eta1 := by linarith only [hs2_eta, hs1_eta, hs2_lt_s1, heta2_lo]
  have hc_rem : ∀ s η : ℝ, 0 < s → s ≤ 0.8411 → -0.0872 ≤ η →
      6.86 ≤ 3 * (7 + 6 * η) / (4 * s ^ 2) := by
    intro s η hs0 hshi hlo
    rw [le_div_iff₀ (by positivity)]
    have hs2 : s ^ 2 ≤ 0.8411 ^ 2 := by nlinarith only [hs0, hshi]
    linarith only [hs2, hlo]
  have hrem1 : 6.86 * eta1 ^ 4 ≤ eta1 ^ 2 * (3 * eta1 ^ 2 * (7 + 6 * eta1) / (4 * s1 u w ^ 2)) := by
    have h1 := hc_rem (s1 u w) eta1 hs1_pos hs1_hi heta1_lo
    have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg (sq_nonneg eta1) 2)
    have hrw : eta1 ^ 2 * (3 * eta1 ^ 2 * (7 + 6 * eta1) / (4 * s1 u w ^ 2)) =
        (eta1 ^ 2) ^ 2 * (3 * (7 + 6 * eta1) / (4 * s1 u w ^ 2)) := by ring
    have hrw2 : (eta1 ^ 2) ^ 2 * 6.86 = 6.86 * eta1 ^ 4 := by ring
    linarith only [h2, hrw, hrw2]
  have hrem2 : 6.86 * eta2 ^ 4 ≤ eta2 ^ 2 * (3 * eta2 ^ 2 * (7 + 6 * eta2) / (4 * s2 u w ^ 2)) := by
    have h1 := hc_rem (s2 u w) eta2 hs2_pos (le_trans hs2_lt_s1.le hs1_hi) heta2_lo
    have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg (sq_nonneg eta2) 2)
    have hrw : eta2 ^ 2 * (3 * eta2 ^ 2 * (7 + 6 * eta2) / (4 * s2 u w ^ 2)) =
        (eta2 ^ 2) ^ 2 * (3 * (7 + 6 * eta2) / (4 * s2 u w ^ 2)) := by ring
    have hrw2 : (eta2 ^ 2) ^ 2 * 6.86 = 6.86 * eta2 ^ 4 := by ring
    linarith only [h2, hrw, hrw2]
  have hrem3 : 6.86 * eta3 ^ 4 ≤ eta3 ^ 2 * (3 * eta3 ^ 2 * (7 + 6 * eta3) / (4 * s3 u w ^ 2)) := by
    have h1 := hc_rem (s3 u w) eta3 hs3_pos (le_trans (le_trans hs3_lt_s2.le hs2_lt_s1.le) hs1_hi) heta3_lo
    have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg (sq_nonneg eta3) 2)
    have hrw : eta3 ^ 2 * (3 * eta3 ^ 2 * (7 + 6 * eta3) / (4 * s3 u w ^ 2)) =
        (eta3 ^ 2) ^ 2 * (3 * (7 + 6 * eta3) / (4 * s3 u w ^ 2)) := by ring
    have hrw2 : (eta3 ^ 2) ^ 2 * 6.86 = 6.86 * eta3 ^ 4 := by ring
    linarith only [h2, hrw, hrw2]
  have hQ_master : 9 * (n : ℝ) ^ 2 *
      ((3 / 4) * (sh * d2 ^ 2 / 2) + (27 / 8) * phi * (1 - phi ^ 2) * d2 ^ 3 +
        6.86 * (sh ^ 2 * d2 ^ 4 / 8)) + 6 * E ≤ Q := by
    have hsum_ge : (3 / 4) * (eta1 ^ 2 + eta2 ^ 2 + eta3 ^ 2) -
        (9 / 2) * (eta1 ^ 3 + eta2 ^ 3 + eta3 ^ 3) +
        6.86 * (eta1 ^ 4 + eta2 ^ 4 + eta3 ^ 4) ≤
        eta1 ^ 2 * ((1 - s1 u w) / s1 u w ^ 2) +
        eta2 ^ 2 * ((1 - s2 u w) / s2 u w ^ 2) +
        eta3 ^ 2 * ((1 - s3 u w) / s3 u w ^ 2) := by
      have ha1 : eta1 ^ 2 * ((1 - s1 u w) / s1 u w ^ 2) =
          (3 / 4) * eta1 ^ 2 - (9 / 2) * eta1 ^ 3 +
          eta1 ^ 2 * (3 * eta1 ^ 2 * (7 + 6 * eta1) / (4 * s1 u w ^ 2)) := by
        linear_combination eta1 ^ 2 * hQ1
      have ha2 : eta2 ^ 2 * ((1 - s2 u w) / s2 u w ^ 2) =
          (3 / 4) * eta2 ^ 2 - (9 / 2) * eta2 ^ 3 +
          eta2 ^ 2 * (3 * eta2 ^ 2 * (7 + 6 * eta2) / (4 * s2 u w ^ 2)) := by
        linear_combination eta2 ^ 2 * hQ2
      have ha3 : eta3 ^ 2 * ((1 - s3 u w) / s3 u w ^ 2) =
          (3 / 4) * eta3 ^ 2 - (9 / 2) * eta3 ^ 3 +
          eta3 ^ 2 * (3 * eta3 ^ 2 * (7 + 6 * eta3) / (4 * s3 u w ^ 2)) := by
        linear_combination eta3 ^ 2 * hQ3
      linarith only [ha1, ha2, ha3, hrem1, hrem2, hrem3]
    rw [hpow2, hpow3, hpow4] at hsum_ge
    have hmul := mul_le_mul_of_nonneg_left hsum_ge (by positivity : 0 ≤ 9 * (n : ℝ) ^ 2)
    rw [hQ_eq]
    linarith only [hmul]
  -- Exact E expansion via `inv_s_ident`
  have hI1 := inv_s_ident (ne_of_gt hs1_pos) hs1_eta
  have hI2 := inv_s_ident (ne_of_gt hs2_pos) hs2_eta
  have hI3 := inv_s_ident (ne_of_gt hs3_pos) hs3_eta
  have hE_master : E ≤ (9 * (n : ℝ) / 2) *
      ((3 / 2) * (sh * d2 ^ 2 / 2) + (27 / 16) * phi * (1 - phi ^ 2) * d2 ^ 3 +
        (9 / (4 * 0.5794)) * (sh ^ 2 * d2 ^ 4 / 8)) := by
    have hinv_le : ∀ s : ℝ, 0.5794 ≤ s → 9 / 4 / s ≤ 9 / (4 * 0.5794) := by
      intro s hs
      have hs0 : 0 < s := by linarith only [hs]
      rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hs]
    have ht1 : eta1 ^ 2 * (9 / 4 * eta1 ^ 2 / s1 u w) ≤ (9 / (4 * 0.5794)) * eta1 ^ 4 := by
      have h1 := hinv_le (s1 u w) (le_trans hs3_lo (le_trans hs3_lt_s2.le hs2_lt_s1.le))
      have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (sq_nonneg eta1) 2)
      have hrw : eta1 ^ 2 * (9 / 4 * eta1 ^ 2 / s1 u w) = 9 / 4 / s1 u w * (eta1 ^ 2) ^ 2 := by ring
      have hrw2 : 9 / (4 * 0.5794) * (eta1 ^ 2) ^ 2 = 9 / (4 * 0.5794) * eta1 ^ 4 := by ring
      linarith only [h2, hrw, hrw2]
    have ht2 : eta2 ^ 2 * (9 / 4 * eta2 ^ 2 / s2 u w) ≤ (9 / (4 * 0.5794)) * eta2 ^ 4 := by
      have h1 := hinv_le (s2 u w) (le_trans hs3_lo hs3_lt_s2.le)
      have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (sq_nonneg eta2) 2)
      have hrw : eta2 ^ 2 * (9 / 4 * eta2 ^ 2 / s2 u w) = 9 / 4 / s2 u w * (eta2 ^ 2) ^ 2 := by ring
      have hrw2 : 9 / (4 * 0.5794) * (eta2 ^ 2) ^ 2 = 9 / (4 * 0.5794) * eta2 ^ 4 := by ring
      linarith only [h2, hrw, hrw2]
    have ht3 : eta3 ^ 2 * (9 / 4 * eta3 ^ 2 / s3 u w) ≤ (9 / (4 * 0.5794)) * eta3 ^ 4 := by
      have h1 := hinv_le (s3 u w) hs3_lo
      have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (sq_nonneg eta3) 2)
      have hrw : eta3 ^ 2 * (9 / 4 * eta3 ^ 2 / s3 u w) = 9 / 4 / s3 u w * (eta3 ^ 2) ^ 2 := by ring
      have hrw2 : 9 / (4 * 0.5794) * (eta3 ^ 2) ^ 2 = 9 / (4 * 0.5794) * eta3 ^ 4 := by ring
      linarith only [h2, hrw, hrw2]
    have hsum_le : eta1 ^ 2 / s1 u w + eta2 ^ 2 / s2 u w + eta3 ^ 2 / s3 u w ≤
        (3 / 2) * (eta1 ^ 2 + eta2 ^ 2 + eta3 ^ 2) -
        (9 / 4) * (eta1 ^ 3 + eta2 ^ 3 + eta3 ^ 3) +
        (9 / (4 * 0.5794)) * (eta1 ^ 4 + eta2 ^ 4 + eta3 ^ 4) := by
      have ha1 : eta1 ^ 2 / s1 u w =
          (3 / 2) * eta1 ^ 2 - (9 / 4) * eta1 ^ 3 + eta1 ^ 2 * (9 / 4 * eta1 ^ 2 / s1 u w) := by
        have h1' : eta1 ^ 2 * (1 / s1 u w) = eta1 ^ 2 / s1 u w := by ring
        linear_combination -h1' + eta1 ^ 2 * hI1
      have ha2 : eta2 ^ 2 / s2 u w =
          (3 / 2) * eta2 ^ 2 - (9 / 4) * eta2 ^ 3 + eta2 ^ 2 * (9 / 4 * eta2 ^ 2 / s2 u w) := by
        have h2' : eta2 ^ 2 * (1 / s2 u w) = eta2 ^ 2 / s2 u w := by ring
        linear_combination -h2' + eta2 ^ 2 * hI2
      have ha3 : eta3 ^ 2 / s3 u w =
          (3 / 2) * eta3 ^ 2 - (9 / 4) * eta3 ^ 3 + eta3 ^ 2 * (9 / 4 * eta3 ^ 2 / s3 u w) := by
        have h3' : eta3 ^ 2 * (1 / s3 u w) = eta3 ^ 2 / s3 u w := by ring
        linear_combination -h3' + eta3 ^ 2 * hI3
      linarith only [ha1, ha2, ha3, ht1, ht2, ht3]
    rw [hpow2, hpow3, hpow4] at hsum_le
    rw [hE_eq]
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 9 * (n : ℝ) / 2)
    linarith only [hmul]
  have hpc := phi_cubic_le_sh hphi_lo hphi_hi
  rw [← hsh_def] at hpc
  have hX2_eq : (n : ℝ) ^ 2 * d2 ^ 2 = X ^ 2 := by rw [hX_def]; ring
  have hd2_cb_nn : 0 ≤ d2 ^ 3 := pow_nonneg hd2_pos.le 3
  constructor
  · intro hphi0
    constructor
    · have h1 : 9 * (n : ℝ) ^ 2 * ((3 / 4) * (sh * d2 ^ 2 / 2)) = 3.375 * sh * X ^ 2 := by
        rw [← hX2_eq]; ring
      have h2 : 0 ≤ 9 * (n : ℝ) ^ 2 *
          ((27 / 8) * phi * (1 - phi ^ 2) * d2 ^ 3 + 6.86 * (sh ^ 2 * d2 ^ 4 / 8)) := by
        have h1m : 0 ≤ 1 - phi ^ 2 := by nlinarith only [hphi0, hphi_hi]
        have ha : 0 ≤ (27 / 8) * phi * (1 - phi ^ 2) * d2 ^ 3 := by positivity
        have hb : 0 ≤ 6.86 * (sh ^ 2 * d2 ^ 4 / 8) := by positivity
        have hc : 0 ≤ 9 * (n : ℝ) ^ 2 := by positivity
        nlinarith only [ha, hb, hc]
      linarith only [hQ_master, h1, h2]
    · have hc3 : (27 / 16) * phi * (1 - phi ^ 2) * d2 ^ 3 ≤ (3 / 8) * sh * d2 ^ 3 := by
        have h1 := mul_le_mul_of_nonneg_right hpc.2 hd2_cb_nn
        linarith only [h1]
      have hc4 : (9 / (4 * 0.5794)) * (sh ^ 2 * d2 ^ 4 / 8) ≤ (2.915 / (9 / 2)) * sh * d2 ^ 4 := by
        have hsh_sq : sh ^ 2 ≤ (4 / 3) * sh := by nlinarith only [hsh_lo, hsh_hi]
        have h1 : (9 / (4 * 0.5794)) * (sh ^ 2 / 8) ≤ (2.915 / (9 / 2)) * sh := by
          nlinarith only [hsh_lo, hsh_sq]
        have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hd2_pos.le 4)
        linarith only [h2]
      have hmid : (9 * (n : ℝ) / 2) *
          ((3 / 2) * (sh * d2 ^ 2 / 2) + (3 / 8) * sh * d2 ^ 3 +
            (2.915 / (9 / 2)) * sh * d2 ^ 4) =
          (27 / 8 + 27 / 16 * d2 + 2.915 * d2 ^ 2) * sh * X ^ 2 / (n : ℝ) := by
        rw [hX_def]; field_simp [ne_of_gt hn_pos]; ring
      have hstep : (9 * (n : ℝ) / 2) *
          ((3 / 2) * (sh * d2 ^ 2 / 2) + (27 / 16) * phi * (1 - phi ^ 2) * d2 ^ 3 +
            (9 / (4 * 0.5794)) * (sh ^ 2 * d2 ^ 4 / 8)) ≤
          (9 * (n : ℝ) / 2) *
          ((3 / 2) * (sh * d2 ^ 2 / 2) + (3 / 8) * sh * d2 ^ 3 +
            (2.915 / (9 / 2)) * sh * d2 ^ 4) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [hc3, hc4]
      linarith only [hE_master, hstep, hmid]
  · intro hphi_neg
    have hcub_np : phi * (1 - phi ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hphi_neg.le (by nlinarith only [hphi_lo, hphi_neg])
    constructor
    · have hc3 : -(3 / 4) * sh * d2 ^ 3 ≤ (27 / 8) * phi * (1 - phi ^ 2) * d2 ^ 3 := by
        have h1 := mul_le_mul_of_nonneg_right hpc.1 hd2_cb_nn
        linarith only [h1]
      have hc4 : (7.71 / 9) * sh * d2 ^ 4 ≤ 6.86 * (sh ^ 2 * d2 ^ 4 / 8) := by
        have hsh_sq : sh ≤ sh ^ 2 := by nlinarith only [hsh_lo]
        have h1 : (7.71 / 9) * sh ≤ 6.86 * (sh ^ 2 / 8) := by nlinarith only [hsh_lo, hsh_sq]
        have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hd2_pos.le 4)
        linarith only [h2]
      have hmid : 9 * (n : ℝ) ^ 2 *
          ((3 / 4) * (sh * d2 ^ 2 / 2) - (3 / 4) * sh * d2 ^ 3 + (7.71 / 9) * sh * d2 ^ 4) =
          (3.375 - 6.75 * d2 + 7.71 * d2 ^ 2) * sh * X ^ 2 := by
        rw [← hX2_eq]; ring
      have hstep : 9 * (n : ℝ) ^ 2 *
          ((3 / 4) * (sh * d2 ^ 2 / 2) - (3 / 4) * sh * d2 ^ 3 + (7.71 / 9) * sh * d2 ^ 4) ≤
          9 * (n : ℝ) ^ 2 *
          ((3 / 4) * (sh * d2 ^ 2 / 2) + (27 / 8) * phi * (1 - phi ^ 2) * d2 ^ 3 +
            6.86 * (sh ^ 2 * d2 ^ 4 / 8)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [hc3, hc4]
      linarith only [hQ_master, hstep, hmid]
    · have hc3 : (27 / 16) * phi * (1 - phi ^ 2) * d2 ^ 3 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith only [hcub_np]) hd2_cb_nn
      have hc4 : (9 / (4 * 0.5794)) * (sh ^ 2 * d2 ^ 4 / 8) ≤ (2.915 / (9 / 2)) * sh * d2 ^ 4 := by
        have hsh_sq : sh ^ 2 ≤ (4 / 3) * sh := by nlinarith only [hsh_lo, hsh_hi]
        have h1 : (9 / (4 * 0.5794)) * (sh ^ 2 / 8) ≤ (2.915 / (9 / 2)) * sh := by
          nlinarith only [hsh_lo, hsh_sq]
        have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hd2_pos.le 4)
        linarith only [h2]
      have hmid : (9 * (n : ℝ) / 2) *
          ((3 / 2) * (sh * d2 ^ 2 / 2) + (2.915 / (9 / 2)) * sh * d2 ^ 4) =
          (27 / 8 + 2.915 * d2 ^ 2) * sh * X ^ 2 / (n : ℝ) := by
        rw [hX_def]; field_simp [ne_of_gt hn_pos]; ring
      have hstep : (9 * (n : ℝ) / 2) *
          ((3 / 2) * (sh * d2 ^ 2 / 2) + (27 / 16) * phi * (1 - phi ^ 2) * d2 ^ 3 +
            (9 / (4 * 0.5794)) * (sh ^ 2 * d2 ^ 4 / 8)) ≤
          (9 * (n : ℝ) / 2) *
          ((3 / 2) * (sh * d2 ^ 2 / 2) + (2.915 / (9 / 2)) * sh * d2 ^ 4) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [hc3, hc4]
      linarith only [hE_master, hstep, hmid]


end

end CheeseCutM
