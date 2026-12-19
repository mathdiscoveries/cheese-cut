# Maximum Unit Cubes Cut by a Plane in `[0, n]³` (`CheeseCutM`)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24490755.svg)](https://doi.org/10.5281/zenodo.24490755)

Lean 4 + Mathlib formalization of the exact maximum number `m(n)` of open unit
cubes `(i, i + 1) × (j, j + 1) × (k, k + 1)` inside `[0, n]³` that a single
real plane `a x + b y + c z = t` in `ℝ³` can meet.

## Headline Unconditional Theorems (`Challenge.lean`)

All 43 compared declarations specified in `Challenge.lean` (which intentionally
holds 43 `sorry` specification placeholders per the Palomar Comparator interface)
are proved unconditionally over `ℝ` in `Solution.lean` and the audited `CheeseCutM`
library modules using only Lean's three standard axioms (`propext`, `Quot.sound`,
`Classical.choice`), with zero `sorry` in `Solution.lean` and `CheeseCutM`, zero
`native_decide`, and zero external certificates; `Challenge.lean` and
`Solution.lean` follow the Palomar Comparator interface (checkable locally via
`lake comparator comparator.json`). These 43 compared declarations comprise
the core headline results listed below together with supporting structural lemmas
(`lemma_P_pairing_bound`, `lemma_C_coupling`, `lemma_H_vertex_principle`,
`prop_V_arr_verify_sound`), boundary instances (`n = 1, 2, 3, 4, 5, 6, 10`),
parity identities, equivalent formulations, and retained `n ≥ 700` statements.
Key headline theorems:

1. `CheeseCutM.theoremM_all_n_unconditional`: `m(n) = F(n) = ⌊(9n² + 4n - 17)/4⌋` for every `n ≥ 3`.
2. `CheeseCutM.barany_frankl_plus_two_refuted_all_n_unconditional`: `m(n) < F(n) + 2` for every `n ≥ 3` (refuting Bárány and Frankl's Section 5 "+2" remark).
3. `CheeseCutM.theorem_A_upper_bound_ge_33`: unconditional analytic upper bound `cutCount n a b c t ≤ F(n)` for every `n ≥ 33` and every nonzero real plane (`(a, b, c) ≠ (0, 0, 0)`).
4. `CheeseCutM.maxCutCount_eq_F_3_to_32`: `m(n) = F(n)` for every `3 ≤ n ≤ 32` (via pure-kernel `ℕ` Farkas-BSP certificates), including `CheeseCutM.maxCutCount_ten` (`m(10) = 230`, settling the open case `230 ≤ m(10) ≤ 246` stated in Bárány and Frankl, *Amer. Math. Monthly* 128, 2021, 543–552).
5. `CheeseCutM.theoremU_bound_all_ge_2`: `cutCount n a b c t ≤ ⌊(9n² + 6n - 20)/4⌋` for every `n ≥ 2` and every nonzero real plane.
6. `CheeseCutM.barany_frankl_lower_bound`: existence of a nonzero real plane cutting exactly `F(n)` open unit cubes for every `n ≥ 3` (proved in `Defs.lean` via Bárány and Frankl's explicit tilted-plane construction; the compared statement in `Challenge.lean` is existential).
7. `CheeseCutM.stdArithPlane_card_le_F_all_n_unconditional` and `CheeseCutM.maxCutCount2D_eq`: the Reveillès–Andres standard arithmetic plane bound for all `n ≥ 3` and the 2D exact law `m₂(n) = 2n - 1` for all `n ≥ 1`.
8. `CheeseCutM.maxCutCount4D_three`: exact four-dimensional optimum `N⁴(3) = 63` over all nonzero real hyperplanes in `ℝ⁴`.

## Scope and Coverage

- **Unconditional in pure-kernel Lean 4:** Every `n ≥ 3` (`3 ≤ n ≤ 32` via Farkas-BSP certificates plus `n ≥ 33` analytically, with zero external certificates), universal upper bound for `n ≥ 2`, lower-bound construction for `n ≥ 3`, core structural lemmas (pairing, coupling, vertex-arrangement soundness), digital-geometry equivalences, 2D exact law, and 4D `n = 3` exact optimum (`maxCutCount4D 3 = 63`).
- **Definition sanity & hypothesis-satisfiability:** `CheeseCutM/Sanity.lean` verifies hypothesis-satisfiability witnesses for every quantified compared theorem in `Challenge.lean` and affirmative/negative calibration tests for the Trusted Definition Surface.

## Prior Work and Antecedents

- **Imre Barany and Peter Frankl**, *"How (not) to cut your cheese"* (`https://doi.org/10.1080/00029890.2021.1901463`) — Poses the problem, constructs the tilted-plane lower bound F(n) = floor((9n^2 + 4n - 17)/4) for even n >= 4 (odd n >= 5 left to the reader; used as the explicit witness in `Defs.lean` to prove the existential compared theorem `CheeseCutM.barany_frankl_lower_bound` for all n >= 3), states the open interval 230 <= m(10) <= 246, and remarks in Section 5 that m(n) >= F(n) + 2 for large n.
- **Imre Barany and Peter Frankl**, *"Cells in the box and a hyperplane"* (`https://doi.org/10.4171/JEMS/1252`) — Asymptotic d-dimensional hyperplane cell-cutting theorem.
- **Eric Andres**, *"Discrete linear objects in dimension n: the standard model"* (`https://doi.org/10.1016/S1524-0703(03)00004-3`, *Graphical Models* 65 (2003), 92–111) — Standard arithmetic plane model related in CheeseCutM/SmallNAndDim.lean.
- **J.-P. Reveillès**, *"Géométrie discrète, calcul en nombres entiers et algorithmique"* (PhD thesis, Université Louis Pasteur, Strasbourg, 1991) — Cited via secondary digital-geometry summaries (including Andres 2003); primary thesis not directly read; digital-geometry terminology (*standard arithmetic plane*) related in CheeseCutM/SmallNAndDim.lean (not formalized here).
- **I. Aliev**, *"On the volume of hyperplane sections of a d-cube"* (`https://doi.org/10.1007/s10474-020-01057-y`, *Acta Math. Hungar.* 163 (2021), no. 2, 547–551) — Full text read (arXiv v2 PDF); proves Bárány–Frankl's normalized section-volume conjecture, cited as background in Section 6 of the companion paper.
- **G. Ambrus, I. Bárány, P. Frankl, and D. Varga**, *"Piercing the chessboard"* (`https://doi.org/10.1137/21M146048X`, *SIAM J. Discrete Math.* 37 (2023), no. 3, 1457–1471) — Full text read (arXiv v3 PDF); follow-up on the distinct 2D chessboard-piercing question cited as background in Section 6 of the companion paper.
- **I. Bárány (joint with P. Frankl)**, *"Cells in the box and a hyperplane"* (`https://doi.org/10.4171/OWR/2020/30`, *Oberwolfach Rep.* 17 (2020), no. 2, Report No. 30/2020, 1477–1480) — Full text read (EMS Open Access PDF); summary of Bárány and Frankl (2021/2023) cited as background in Section 6 of the companion paper.
- **J. Kalarickal, D. Rotunno, S. Singh, and T. Tkocz**, *"Convexity properties of sections of 1-symmetric bodies and Rademacher sums"* (`https://arxiv.org/abs/2312.13922`, *Proc. Amer. Math. Soc. Ser. B* 12 (2025), 187–196) — Full text of arXiv v3 read; background reference on sections of 1-symmetric bodies restating the 2021 3D bounds on m(n), cited in Section 6 of the companion paper.
- **J.-L. Marichal and M. J. Mossinghoff**, *"Slices, slabs, and sections of the unit hypercube"* (`https://arxiv.org/abs/math/0607715`, *Online J. Anal. Comb.* 3 (2008), Art. 1, 11 pp.) — Full text read; Eulerian-number formulas for hypercube diagonal slabs cited as background in Section 6 of the companion paper.
- **P. Nayar and T. Tkocz**, *"Extremal sections and projections of certain convex bodies: a survey"* (`https://doi.org/10.1515/9783110775389-008`, in *Harmonic Analysis and Convexity*, Adv. Anal. Geom. 9, De Gruyter, Berlin, 2023, pp. 343–390) — Full text read (arXiv preprint); survey of cube-section problems cited as background in Section 6 of the companion paper.
- **American High School Mathematics Examination (MAA)**, *"46th Annual AHSME (1995), Problem 30"* (`https://wiki.randommath.com/ahsme/1995/problem-30`) — Fixed diagonal bisecting-plane calculation showing `x + y + z = 9/2` cuts `19` open unit cubes in `[0, 3]³` (formalized by `CheeseCutM.cutCount_three_ahsme_bisector`), distinct from the unrestricted maximum over all nonzero planes `m(3) = 19` (`CheeseCutM.maxCutCount_three`). Problem statement and answer verified from secondary web transcription; official MAA print booklet not directly inspected.

## Provenance and Review

Discovered, formalized, and internally checked by AI systems. Not yet refereed by a human mathematician.
Prior-work searches logged across OEIS, arXiv, zbMATH Open, CORE, Google
Scholar, and citing literature (together with primary reads of Bárány–Frankl
2021, Bárány–Frankl 2023, and Andres 2003) found no prior proof of the upper
bounds or exact values above `n = 4`; MathSciNet, print books, and paywalled
print booklets have not been inspected directly.

## Local Verification

```sh
lake exe cache get
lake build Challenge Solution CheeseCutM
lake env lean CheeseCutM/Verify.lean
lake comparator comparator.json
```

## License

Apache-2.0 (see `LICENSE`).

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
