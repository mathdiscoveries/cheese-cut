# Maximum Unit Cubes Cut by a Plane in `[0, n]³` (`CheeseCutM`)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24490755.svg)](https://doi.org/10.5281/zenodo.24490755)

Unconditional pure-kernel Lean 4.35 + Mathlib formalization over `ℝ` proving the
exact maximum number `m(n)` of open unit cubes `(i, i + 1) × (j, j + 1) × (k, k + 1)`
inside `[0, n]³` met by a single nonzero real plane `a x + b y + c z = t` equals
`F(n) = ⌊(9n² + 4n - 17)/4⌋` for **every** integer `n ≥ 3`, with **zero external
certificates**.

Covers **all 8 of 8 main results (100%)** and **all 8 of 8 abstract claims (100%)**
via **42 compared theorems** in `Challenge.lean` / `Solution.lean` (`200` audited
public declarations across `16` proof modules over `CheeseCutM/Spec.lean` in
`CheeseCutM/Verify.lean`, zero `sorry`, zero `native_decide`, standard axioms
`propext`, `Quot.sound`, and `Classical.choice` only).

- **Companion preprint, interactive Lean 4 Proof Blueprint, and verification archive:** https://mathdiscoveries.org/results/cheese-cut
- **Author:** Tyler B. Hughes (AI-assisted mathematical research and formalization; unrefereed)

## Headline Unconditional Theorems (`Challenge.lean`)

1. `CheeseCutM.theoremM_all_n_unconditional`: `maxCutCount n = F n` for **every `n ≥ 3`** (zero external certificates, joining `3 ≤ n ≤ 32` directly to `n ≥ 33`).
2. `CheeseCutM.barany_frankl_plus_two_refuted_all_n_unconditional`: `maxCutCount n < F n + 2` for **every `n ≥ 3`** (refuting Bárány and Frankl's Section 5 "+2" remark across all sizes).
3. `CheeseCutM.maxCutCount_eq_F_3_to_32`: `maxCutCount n = F n` for every `3 ≤ n ≤ 32` (direct bounds at `n = 3, 4` and 28 pure-kernel `ℕ` Farkas-BSP trees with 1,299 leaves for `5 ≤ n ≤ 32`).
4. `CheeseCutM.maxCutCount_ten`: `maxCutCount 10 = 230` (settling the open case `230 ≤ m(10) ≤ 246` stated in Bárány and Frankl, *Amer. Math. Monthly* 128, 2021, 543–552).
5. `CheeseCutM.theorem_A_upper_bound_ge_33`: uniform pure real-analytic upper bound `cutCount n a b c t ≤ F n` for **every `n ≥ 33`** (lowering the earlier `n ≥ 700` threshold and eliminating all external C certificates).
6. `CheeseCutM.barany_frankl_lower_bound`: for every `n ≥ 3`, an explicit tilted plane cuts exactly `F n` open unit cubes in both parities.
7. `CheeseCutM.theoremU_bound_all_ge_2`: universal upper bound `cutCount n a b c t ≤ ⌊(9n² + 6n - 20)/4⌋` for every `n ≥ 2` and every nonzero real plane (`U(10) = 235`).
8. `CheeseCutM.prop_V_arr_verify_sound`: standalone pure-kernel soundness of vertex-arrangement verification for `n ≥ 16` (`lemma_H_vertex_principle`, `lemma_P_pairing_bound`, and `lemma_C_coupling` are also compared).

Also compared: boundary exceptions `m(1) = 1 ≠ F(1)`, `m(2) = 7 ≠ F(2)`, the
unconditional Reveillès–Andres standard arithmetic plane bound `≤ F(n)` for every
`n ≥ 3` (`stdArithPlane_card_le_F_all_n_unconditional`), and the exact 2D law
`m₂(n) = 2n - 1` (`maxCutCount2D_eq`).

## Local Verification

```sh
lake exe cache get
lake build Challenge Solution CheeseCutM
lake env lean CheeseCutM/Verify.lean
lake comparator comparator.json
```

## Prior Work and Antecedents

- **Imre Barany, Peter Frankl**, *"How (not) to cut your cheese"* ([doi:10.1080/00029890.2021.1901463](https://doi.org/10.1080/00029890.2021.1901463)) — Poses the problem, constructs the tilted-plane lower bound F(n) = floor((9n^2 + 4n - 17)/4) for even n >= 4 (odd n >= 5 left to the reader; formalized for all n >= 3 by CheeseCutM.barany_frankl_lower_bound), states the open interval 230 <= m(10) <= 246 (settled unconditionally by CheeseCutM.maxCutCount_ten), and remarks in Section 5 that F(n) can be improved by 2 for large n (refuted for all n >= 3 by CheeseCutM.barany_frankl_plus_two_refuted_all_n_unconditional).
- **Imre Barany, Peter Frankl**, *"Cells in the box and a hyperplane"* ([doi:10.4171/JEMS/1252](https://doi.org/10.4171/JEMS/1252)) — Asymptotic d-dimensional hyperplane cell-cutting theorem.
- **Eric Andres**, *"Discrete linear objects in dimension n: the standard model"* ([doi:10.1016/S1524-0703(03](https://doi.org/10.1016/S1524-0703(03)) — Standard arithmetic plane model formalized unconditionally for all n >= 3 in CheeseCutM.

## Provenance and Review

Discovered, formalized, and audited (including blind cross-family statement-fidelity
audit) by AI systems built and directed by Tyler B. Hughes. No human
mathematician has yet refereed the proof. Classification of all maximizing planes
in `[0, n]³` and the optimal four-dimensional normal family remain open.

## License

Apache-2.0 (see `LICENSE`).
