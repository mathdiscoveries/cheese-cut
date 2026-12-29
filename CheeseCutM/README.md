# `CheeseCutM` — Lean 4 + Mathlib Formalization of the 3D Cheese-Cutting Law

Unconditional pure-kernel Lean 4 + Mathlib formalization over `ℝ` proving the exact
maximum number `m(n)` of open unit cubes of `[0, n]³` cut by a single real plane
`a x + b y + c z = t` in `ℝ³`:

$$m(n) = F(n) = \left\lfloor \frac{9n^2 + 4n - 17}{4} \right\rfloor \quad \text{for every } n \ge 3,$$

with sharp boundary exceptions `m(1) = 1 ≠ F(1) = 0` (where `F(1) = 0` uses natural-number
truncated subtraction in Lean, whereas `(9·1² + 4·1 - 17)/4 = -1` over `ℤ`) and
`m(2) = 7 ≠ F(2) = 6`. In particular, Bárány and Frankl's (2021) lower-bound construction
is exact for every `n ≥ 3`, their open case `n = 10` (`m(10) = 230`) is proved
unconditionally, their Section 5 remark asserting `m(n) ≥ F(n) + 2` for large `n` is
refuted unconditionally for every `n ≥ 3`, and the 4D exact optimum `maxCutCount4D 3 = 63`
is proved unconditionally with zero external certificates. `Challenge.lean` and `Solution.lean`
expose 43 compared declarations (core headline theorems alongside supporting structural
lemmas, boundary instances, parity identities, equivalent formulations, and retained
`n ≥ 700` statements).

## Module Layout

| File | Role |
|---|---|
| [`Spec.lean`](Spec.lean) | Core public definitions synced with `Challenge.lean`. |
| [`CoreCount.lean`](CoreCount.lean) | Pure `Nat`/`Int` diagonal-layer and Bárány–Frankl slab counting. |
| [`Defs.lean`](Defs.lean) | Faithful `ℝ³` open-unit-cube definitions (`OpenCube`, `plane`, `Meets`, `cutCount`, `maxCutCount`, `F`, `D`, `T2`, `Tstar`), symmetry reduction, identity `D_eq_Tstar`, and Bárány–Frankl lower bound (`barany_frankl_lower_bound`, `F_le_maxCutCount`) for all `n ≥ 3`. |
| [`Phase4.lean`](Phase4.lean) | Unconditional Phase 4 foundation over `ℝ`: diagonal-line decomposition, lattice triangle count `Delta`, Theorem U, Corollary U2, strict-ordering perturbation, and Reduction R. |
| [`Pairing.lean`](Pairing.lean) | Lemma P (`lemma_P_pairing_bound`, `lemma_P_sum_B`), Corollary P1 (`cor_P1_quad_bound`), and Lemma C (`lemma_C_coupling`). |
| [`VertexPrinciple.lean`](VertexPrinciple.lean) | Lemma H (`lemma_H_vertex_principle`) over `ℝ²`, half-plane arrangement representation, and Proposition V (`prop_V_arr_verify_sound`). |
| [`TheoremA.lean`](TheoremA.lean) | Unconditional analytic upper bound for `n ≥ 700` (`theorem_A_ge_700`, `theorem_A_upper_bound_ge_700`). |
| [`SmallNAndDim.lean`](SmallNAndDim.lean) | Boundary sharpness (`m(1) = 1`, `m(2) = 7`), direct bounds at `n = 3, 4` and pure-kernel `ℕ` Farkas-BSP certificates for `5 ≤ n ≤ 32`, closing `3 ≤ n ≤ 32` (including `m(10) = 230`), universal upper bound for `n ≥ 2`, parity identities, Reveillès–Andres arithmetic plane equivalence, exact 2D law `m₂(n) = 2n - 1`, and exact 4D `n = 3` optimum `maxCutCount4D 3 = 63`. |
| [`Main.lean`](Main.lean) | Retained `n ≥ 700` headline theorems (`theoremM_ge_700`, `maxCutCount_eq_F_ge_700`, `barany_frankl_plus_two_refuted_ge_700`). |
| [`MaxLeanAlg.lean`](MaxLeanAlg.lean) – [`MaxLeanAnalytic.lean`](MaxLeanAnalytic.lean) | Pure real-analytic inequalities (`MaxLeanAlg`, `MaxLeanII1`, `MaxLeanII2`, `MaxLeanCaseI`, `MaxLeanCaseII1`, `MaxLeanCaseII2`, `MaxLeanAnalytic`) closing all `n ≥ 33` (`theorem_A_ge_33`, `theorem_A_upper_bound_ge_33`) with zero external certificates. |
| [`MaxLean.lean`](MaxLean.lean) | Unconditional all-`n ≥ 3` headline theorems (`theoremM_all_n_unconditional`, `barany_frankl_plus_two_refuted_all_n_unconditional`, `cutCount_le_F_all_n_unconditional`, `stdArithPlane_card_le_F_all_n_unconditional`). |
| [`Sanity.lean`](Sanity.lean) | Hypothesis-satisfiability witnesses for every quantified compared theorem in `Challenge.lean` and affirmative/negative definition calibration tests. |
| [`Verify.lean`](Verify.lean) | Standard-axiom audit of the 202 explicitly listed public declarations (`propext`, `Classical.choice`, `Quot.sound` only; zero `sorry`, zero `native_decide`). |

## Verification

```bash
lake exe cache get
lake build Challenge Solution CheeseCutM CheeseCutM.Sanity
lake env lean CheeseCutM/Verify.lean
lake comparator comparator.json
```

Companion page and archived materials: https://mathdiscoveries.org/results/cheese-cut
