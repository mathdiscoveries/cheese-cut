/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Maximum Open Unit Cubes Cut by a Plane in `[0, n]³`

Unconditional pure-kernel Lean 4 + Mathlib specification of the exact maximum
number `m(n)` of open unit cubes `(i, i + 1) × (j, j + 1) × (k, k + 1)` inside
`[0, n]³` met by a single nonzero real plane `a x + b y + c z = t` in `ℝ³`,
proving `m(n) = F(n) = ⌊(9n² + 4n - 17)/4⌋` and `m(n) < F(n) + 2` for EVERY
`n ≥ 3` with zero external certificates.

This module states 43 unconditional compared declarations over `ℝ`, comprising
the core headline results (exact law `m(n) = F(n)` for `n ≥ 3`, `+2` refutation,
`3 ≤ n ≤ 32` closure, `n ≥ 33` analytic upper bound, lower-bound construction,
universal upper bound, 4D optimum `maxCutCount4D 3 = 63`, digital-plane bound,
and 2D law `m₂(n) = 2n - 1`) together with supporting structural lemmas
(`lemma_P_pairing_bound`, `lemma_C_coupling`, `lemma_H_vertex_principle`,
`prop_V_arr_verify_sound`), boundary instances (`n = 1, 2, 3, 4, 5, 6, 10`),
parity identities, equivalent formulations, and retained `n ≥ 700` statements.
-/

@[expose] public section

namespace CheeseCutM

open Finset

/-! ### Core 3D definitions -/

/-- A cell indexed by the lower corner `(i, j, k)` of its unit cube. -/
abbrev Cell := ℕ × ℕ × ℕ

/-- The plane `a x + b y + c z = t` in `ℝ³`. -/
def plane (a b c t : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | a * p.1 + b * p.2.1 + c * p.2.2 = t}

/-- The open unit cube `(i, i + 1) × (j, j + 1) × (k, k + 1)` in `ℝ³`. -/
def OpenCube (z : Cell) : Set (ℝ × ℝ × ℝ) :=
  {p | (z.1 : ℝ) < p.1 ∧ p.1 < (z.1 : ℝ) + 1 ∧
       (z.2.1 : ℝ) < p.2.1 ∧ p.2.1 < (z.2.1 : ℝ) + 1 ∧
       (z.2.2 : ℝ) < p.2.2 ∧ p.2.2 < (z.2.2 : ℝ) + 1}

/-- The plane `a x + b y + c z = t` cuts (meets the interior of) `OpenCube z`. -/
def Meets (a b c t : ℝ) (z : Cell) : Prop :=
  (plane a b c t ∩ OpenCube z).Nonempty

/-- `(a, b, c)` is a nonzero normal vector in `ℝ³`. -/
def IsNormal (a b c : ℝ) : Prop := (a, b, c) ≠ (0, 0, 0)

/-- The `n³` unit cube indices `{0, …, n - 1}³`. -/
def cells (n : ℕ) : Finset Cell := range n ×ˢ range n ×ˢ range n

open Classical in
/-- The finite set of cells in `[0, n]³` whose open unit cubes the plane meets. -/
noncomputable def cutSet (n : ℕ) (a b c t : ℝ) : Finset Cell :=
  (cells n).filter (Meets a b c t)

/-- The number of open unit cubes of `[0, n]³` cut by `a x + b y + c z = t`. -/
noncomputable def cutCount (n : ℕ) (a b c t : ℝ) : ℕ :=
  (cutSet n a b c t).card

/-- `m(n)`: the maximum number of open unit cubes of `[0, n]³` cut by one plane. -/
noncomputable def maxCutCount (n : ℕ) : ℕ :=
  sSup {k | ∃ a b c t : ℝ, IsNormal a b c ∧ cutCount n a b c t = k}

/-- Bárány–Frankl formula `F(n) = ⌊(9n² + 4n - 17)/4⌋`. -/
def F (n : ℕ) : ℕ := (9 * n ^ 2 + 4 * n - 17) / 4

/-- Target number of missed diagonal lines `D(n) = 3n² - 3n + 1 - F(n)`. -/
def D (n : ℕ) : ℕ := 3 * n ^ 2 - 3 * n + 1 - F n

/-- Tent-sum function `T2(m) = ⌊(m + 1)² / 4⌋` for `m ≥ 1`, `0` for `m ≤ 0`. -/
def T2 (m : ℤ) : ℕ :=
  if m ≤ 0 then 0 else (m + 1).toNat ^ 2 / 4

/-- Baseline pairing sum `T*(n) = T2(h - 2) + 2 T2(h - 3)` with `h = n - 1`. -/
def Tstar (n : ℕ) : ℕ :=
  T2 ((n : ℤ) - 3) + 2 * T2 ((n : ℤ) - 4)

/-- Universal upper bound `⌊(9n² + 6n - 20)/4⌋` for `n ≥ 2`. -/
def Ubound (n : ℕ) : ℕ := (9 * n ^ 2 + 6 * n - 20) / 4

/-- Closed-form maximum `m_diag(n) = ⌊(9n² - 5 - 3[n even])/4⌋` of `(1, 1, 1)` slices. -/
def mDiagFormula (n : ℕ) : ℕ :=
  if n = 1 then 1 else (9 * n ^ 2 - (if n % 2 = 0 then 8 else 5)) / 4

/-! ### Lattice triangles, cone coordinates, pairing, coupling, and vertex arrangement -/

noncomputable section

open Classical in
/-- Unbounded `ℕ²` lattice triangle `{(a, b) ∈ ℕ² : p a + q b < c}` (valid for `p, q > 0`). -/
def triNat (p q c : ℝ) : Finset (ℕ × ℕ) :=
  (range ⌈c / p⌉₊ ×ˢ range ⌈c / q⌉₊).filter (fun ab => p * (ab.1 : ℝ) + q * (ab.2 : ℝ) < c)

/-- `Δ(p, q; c) = #{(a, b) ∈ ℕ² : p a + q b < c}` (for `p, q > 0`). -/
def Delta (p q c : ℝ) : ℕ := (triNat p q c).card

/-- Localization cone radius `r(n) = √(8 / (27 (n + 6)))`. -/
def rad (n : ℕ) : ℝ := Real.sqrt (8 / (27 * ((n : ℝ) + 6)))

/-- Normalized sorted normal coordinates parameterized by `(u, w)`. -/
def x1 (u w : ℝ) : ℝ := (1 - 2 * u - w) / 3
def x2 (u w : ℝ) : ℝ := (1 + u - w) / 3
def x3 (u w : ℝ) : ℝ := (1 + u + 2 * w) / 3

/-- Pair weight sums `s_k = 1 - x_k`. -/
def s1 (u w : ℝ) : ℝ := 1 - x1 u w
def s2 (u w : ℝ) : ℝ := 1 - x2 u w
def s3 (u w : ℝ) : ℝ := 1 - x3 u w

/-- The six triangle thresholds `α_k = (1 - x_k) h - t` and `β_k = t - h x_k - 1` (`h = n - 1`). -/
def alpha1 (n : ℕ) (u w t : ℝ) : ℝ := s1 u w * ((n - 1 : ℕ) : ℝ) - t
def beta1  (n : ℕ) (u w t : ℝ) : ℝ := t - ((n - 1 : ℕ) : ℝ) * x1 u w - 1
def alpha2 (n : ℕ) (u w t : ℝ) : ℝ := s2 u w * ((n - 1 : ℕ) : ℝ) - t
def beta2  (n : ℕ) (u w t : ℝ) : ℝ := t - ((n - 1 : ℕ) : ℝ) * x2 u w - 1
def alpha3 (n : ℕ) (u w t : ℝ) : ℝ := s3 u w * ((n - 1 : ℕ) : ℝ) - t
def beta3  (n : ℕ) (u w t : ℝ) : ℝ := t - ((n - 1 : ℕ) : ℝ) * x3 u w - 1

/-- Total number of lattice points in the six triangles for direction `(u, w)` and offset `t`. -/
def missedCount (n : ℕ) (u w t : ℝ) : ℕ :=
  (Delta (x2 u w) (x3 u w) (alpha1 n u w t) + Delta (x2 u w) (x3 u w) (beta1 n u w t)) +
  (Delta (x1 u w) (x3 u w) (alpha2 n u w t) + Delta (x1 u w) (x3 u w) (beta2 n u w t)) +
  (Delta (x1 u w) (x2 u w) (alpha3 n u w t) + Delta (x1 u w) (x2 u w) (beta3 n u w t))

/-- Maximum height of the tent at level `S`: `cap(S) = ⌊S/2⌋ + 1`. -/
def cap (S : ℕ) : ℕ := S / 2 + 1

/-- Pairing level height `L(S)` from Lemma P. -/
def Lval (p q g : ℝ) (S : ℕ) : ℕ :=
  if p < q then min (cap S) ⌈(g - p * (S : ℝ)) / (q - p)⌉₊
  else if p * (S : ℝ) < g then cap S else 0

/-- Pairing lower bound `G(S) = T2(S + 1) - T2(S + 1 - 2 L(S))`. -/
def Gval (p q g : ℝ) (S : ℕ) : ℕ :=
  T2 ((S : ℤ) + 1) - T2 ((S : ℤ) + 1 - 2 * (Lval p q g S : ℤ))

/-- Combined thresholds `γ_k = α_k + β_k = 2 h s_k - n` (independent of `t`). -/
def gamma1 (n : ℕ) (u w : ℝ) : ℝ := 2 * ((n - 1 : ℕ) : ℝ) * s1 u w - (n : ℝ)
def gamma2 (n : ℕ) (u w : ℝ) : ℝ := 2 * ((n - 1 : ℕ) : ℝ) * s2 u w - (n : ℝ)
def gamma3 (n : ℕ) (u w : ℝ) : ℝ := 2 * ((n - 1 : ℕ) : ℝ) * s3 u w - (n : ℝ)

/-- Level pairing bounds `G_k(S)` for pairs 1, 2, 3. -/
def G1 (n : ℕ) (u w : ℝ) (S : ℕ) : ℕ := Gval (x2 u w) (x3 u w) (gamma1 n u w) S
def G2 (n : ℕ) (u w : ℝ) (S : ℕ) : ℕ := Gval (x1 u w) (x3 u w) (gamma2 n u w) S
def G3 (n : ℕ) (u w : ℝ) (S : ℕ) : ℕ := Gval (x1 u w) (x2 u w) (gamma3 n u w) S

/-- Supremum pairing bounds `B_k(u, w) = sup_S G_k(S)` for pairs 1, 2, 3. -/
def B1 (n : ℕ) (u w : ℝ) : ℕ := sSup {m : ℕ | ∃ S : ℕ, G1 n u w S = m}
def B2 (n : ℕ) (u w : ℝ) : ℕ := sSup {m : ℕ | ∃ S : ℕ, G2 n u w S = m}
def B3 (n : ℕ) (u w : ℝ) : ℕ := sSup {m : ℕ | ∃ S : ℕ, G3 n u w S = m}

/-- The open coupling region `K` for even `n = 2c + 4 ≥ 6`. -/
def inK (c : ℕ) (u w : ℝ) : Prop :=
  (3 * (c : ℝ) + 8) * u - (3 * (c : ℝ) + 5) * w < 1 ∧
    (3 * (c : ℝ) + 5) * u + (6 * (c : ℝ) + 13) * w < 1

/-- An affine form `(a, b, c)` representing `a u + b w + c`. -/
abbrev AffForm := ℝ × ℝ × ℝ

/-- Value of affine form `(a, b, c)` at `(u, w)`. -/
def evalForm (ℓ : AffForm) (p : ℝ × ℝ) : ℝ :=
  ℓ.1 * p.1 + ℓ.2.1 * p.2 + ℓ.2.2

/-- 2×2 determinant `a₁ b₂ - b₁ a₂` of two affine forms (nonzero iff non-parallel). -/
def detForm (ℓ₁ ℓ₂ : AffForm) : ℝ :=
  ℓ₁.1 * ℓ₂.2.1 - ℓ₁.2.1 * ℓ₂.1

/-- Non-degeneracy: the linear part `(a, b)` is nonzero. -/
def NonDegen (ℓ : AffForm) : Prop := (ℓ.1, ℓ.2.1) ≠ (0, 0)

/-- The closed cone triangle `Z(R₁) = {(u, w) ∈ ℝ² : u ≥ 0, w ≥ 0, u + 2w ≤ R₁}`. -/
def inZone (R1 : ℝ) (p : ℝ × ℝ) : Prop :=
  0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + 2 * p.2 ≤ R1

/-- The three boundary forms defining `Z(R₁)` as `{evalForm ℓ p ≤ 0}`. -/
def sideU : AffForm := (-1, 0, 0)
def sideW : AffForm := (0, -1, 0)
def sideTop (R1 : ℝ) : AffForm := (1, 2, -R1)

/-- A point `v ∈ Z(R₁)` is an arrangement vertex of `A` iff two non-parallel lines of `A` meet at `v`. -/
def IsVertex (R1 : ℝ) (A : Finset AffForm) (v : ℝ × ℝ) : Prop :=
  inZone R1 v ∧ ∃ ℓ₁ ∈ A, ∃ ℓ₂ ∈ A, detForm ℓ₁ ℓ₂ ≠ 0 ∧ evalForm ℓ₁ v = 0 ∧ evalForm ℓ₂ v = 0

/-- The affine form `N_k(S) - 3 (L' - 1) d_k` whose positive half-plane is `H_k(S, L')`. -/
def hpForm (k : Fin 3) (n S L' : ℕ) : AffForm :=
  let h : ℝ := ((n - 1 : ℕ) : ℝ)
  let Sr : ℝ := (S : ℝ)
  let Lm : ℝ := ((L' - 1 : ℕ) : ℝ)
  match k with
  | ⟨0, _⟩ => (4 * h - Sr, 2 * h + Sr - 3 * Lm, h - 3 - Sr)
  | ⟨1, _⟩ => (2 * Sr - 2 * h - 3 * Lm, 2 * h + Sr - 3 * Lm, h - 3 - Sr)
  | ⟨2, _⟩ => (2 * Sr - 2 * h - 3 * Lm, Sr - 4 * h, h - 3 - Sr)

/-- The two affine forms defining the open coupling region `K` for even `n = 2c + 4`. -/
def KForm1 (c : ℕ) : AffForm := (-(3 * (c : ℝ) + 8), 3 * (c : ℝ) + 5, 1)
def KForm2 (c : ℕ) : AffForm := (-(3 * (c : ℝ) + 5), -(6 * (c : ℝ) + 13), 1)

/-- Parameters of a vertex-arrangement verification run for box size `n`. -/
structure ArrVerifyCfg where
  R1 : ℝ
  slo : Fin 3 → ℕ
  shi : Fin 3 → ℕ
  Fp : ℕ
  TUP : ℕ

open Classical in
/-- The finite line arrangement `A(cfg)` for Proposition V. -/
def arrLines (n : ℕ) (cfg : ArrVerifyCfg) : Finset AffForm :=
  let hpAll : Finset AffForm :=
    (Finset.univ : Finset (Fin 3)).biUnion fun k =>
      (Finset.Icc (cfg.slo k) (cfg.shi k)).biUnion fun S =>
        (Finset.Icc (max 1 (cap S - cfg.Fp)) (cap S)).image fun L' => hpForm k n S L'
  let base : Finset AffForm :=
    {sideU, sideW, sideTop cfg.R1} ∪ hpAll.filter (fun ℓ => NonDegen ℓ)
  if Even n then base ∪ {KForm1 ((n - 4) / 2), KForm2 ((n - 4) / 2)} else base

/-- Half-plane fullness indicator for pair `k` at level `S`. -/
def isFullHp (k : Fin 3) (n S : ℕ) (p : ℝ × ℝ) : Prop :=
  0 < evalForm (hpForm k n S (cap S)) p

open Classical in
/-- Truncated level height `L_trunc(k, S)` from the top `Fp + 1` half-planes at level `S`. -/
def Ltrunc (k : Fin 3) (n Fp S : ℕ) (p : ℝ × ℝ) : ℕ :=
  let lo := max 1 (cap S - Fp)
  if 0 < evalForm (hpForm k n S lo) p then
    (lo - 1) + ((Finset.Icc lo (cap S)).filter (fun L' => 0 < evalForm (hpForm k n S L') p)).card
  else 0

/-- Truncated pairing value `G_trunc(k, S) = T2(S + 1) - T2(S + 1 - 2 L_trunc(k, S))`. -/
def Gtrunc (k : Fin 3) (n Fp S : ℕ) (p : ℝ × ℝ) : ℕ :=
  T2 ((S : ℤ) + 1) - T2 ((S : ℤ) + 1 - 2 * (Ltrunc k n Fp S p : ℤ))

open Classical in
/-- Largest full level `S_k ∈ [slo, shi]`. -/
def lastFull (k : Fin 3) (n slo shi : ℕ) (p : ℝ × ℝ) : ℕ :=
  ((Finset.Icc slo shi).filter (fun S => isFullHp k n S p)).sup id

open Classical in
/-- Truncated pairing bound `bt_k(p)` for pair `k`. -/
def btPair (k : Fin 3) (n : ℕ) (cfg : ArrVerifyCfg) (p : ℝ × ℝ) : ℕ :=
  if isFullHp k n (cfg.slo k) p then
    let Sk := lastFull k n (cfg.slo k) (cfg.shi k) p
    max (T2 ((Sk : ℤ) + 1))
      ((Finset.Ioc Sk (min (cfg.shi k) (Sk + 1 + cfg.TUP))).sup (fun S => Gtrunc k n cfg.Fp S p))
  else 0

open Classical in
/-- Total arrangement valuation `arrVal(p)`. -/
def arrVal (n : ℕ) (cfg : ArrVerifyCfg) (p : ℝ × ℝ) : ℕ :=
  if isFullHp 0 n (cfg.slo 0) p ∧ isFullHp 1 n (cfg.slo 1) p ∧ isFullHp 2 n (cfg.slo 2) p then
    let s := btPair 0 n cfg p + btPair 1 n cfg p + btPair 2 n cfg p
    if Even n then max s (if inK ((n - 4) / 2) p.1 p.2 then Tstar n + 1 else 0) else s
  else 0

/-- Passing condition `ArrVerifyPass n cfg` for Proposition V. -/
def ArrVerifyPass (n : ℕ) (cfg : ArrVerifyCfg) : Prop :=
  3 * rad n ≤ cfg.R1 ∧
  (∀ k : Fin 3, cfg.slo k ≤ cfg.shi k) ∧
  (∀ v : ℝ × ℝ, IsVertex cfg.R1 (arrLines n cfg) v → v ≠ (0, 0) → D n ≤ arrVal n cfg v)

/-! ### 2D grid and Reveillès–Andres standard arithmetic plane definitions -/

/-- A planar grid cell indexed by its lower-left corner `(i, j) ∈ ℕ²`. -/
abbrev Cell2D := ℕ × ℕ

/-- The line `a x + b y = t` in `ℝ²`. -/
def line2D (a b t : ℝ) : Set (ℝ × ℝ) := {p | a * p.1 + b * p.2 = t}

/-- The open unit square `(i, i + 1) × (j, j + 1)` in `ℝ²`. -/
def OpenSquare (z : Cell2D) : Set (ℝ × ℝ) :=
  {p | (z.1 : ℝ) < p.1 ∧ p.1 < (z.1 : ℝ) + 1 ∧ (z.2 : ℝ) < p.2 ∧ p.2 < (z.2 : ℝ) + 1}

/-- The line `a x + b y = t` cuts (meets the interior of) `OpenSquare z`. -/
def Meets2D (a b t : ℝ) (z : Cell2D) : Prop := (line2D a b t ∩ OpenSquare z).Nonempty

/-- `(a, b)` is a nonzero normal vector in `ℝ²`. -/
def IsNormal2D (a b : ℝ) : Prop := (a, b) ≠ (0, 0)

/-- The `n²` unit square indices `{0, …, n - 1}²`. -/
def cells2D (n : ℕ) : Finset Cell2D := range n ×ˢ range n

open Classical in
/-- The finite set of open unit squares in `[0, n]²` cut by `a x + b y = t`. -/
def cutSet2D (n : ℕ) (a b t : ℝ) : Finset Cell2D := (cells2D n).filter (Meets2D a b t)

/-- Number of open unit squares of `[0, n]²` cut by `a x + b y = t`. -/
def cutCount2D (n : ℕ) (a b t : ℝ) : ℕ := (cutSet2D n a b t).card

/-- `m₂(n)`: maximum number of open unit squares of `[0, n]²` cut by a single line. -/
def maxCutCount2D (n : ℕ) : ℕ :=
  sSup {k | ∃ a b t : ℝ, IsNormal2D a b ∧ cutCount2D n a b t = k}

/-- Reveillès (1991) analytical standard arithmetic plane. -/
def stdArithPlaneZ (a b c : ℕ) (m : ℤ) (z : Cell) : Prop :=
  m ≤ ((a * z.1 + b * z.2.1 + c * z.2.2 : ℕ) : ℤ) ∧
    ((a * z.1 + b * z.2.1 + c * z.2.2 : ℕ) : ℤ) < m + ((a + b + c : ℕ) : ℤ)

instance instDecidablePredStdArithPlaneZ (a b c : ℕ) (m : ℤ) :
    DecidablePred (stdArithPlaneZ a b c m) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Andres (2003) centered-voxel standard arithmetic plane. -/
def andresVoxelPlane (a b c : ℝ) (B : ℝ) (z : Cell) : Prop :=
  B - (a + b + c) / 2 ≤ a * ((z.1 : ℝ) + 1 / 2) + b * ((z.2.1 : ℝ) + 1 / 2) +
    c * ((z.2.2 : ℝ) + 1 / 2) ∧
  a * ((z.1 : ℝ) + 1 / 2) + b * ((z.2.1 : ℝ) + 1 / 2) + c * ((z.2.2 : ℝ) + 1 / 2) <
    B + (a + b + c) / 2

/-! ### 4D grid and hyperplane definitions -/

/-- A point in `ℝ⁴`. -/
abbrev Pt4D := Fin 4 → ℝ

/-- A 4D grid cell indexed by its lower corner `z : Fin 4 → ℕ`. -/
abbrev Cell4D := Fin 4 → ℕ

/-- Explicit constructor for a 4-vector `Fin 4 → α`. -/
def vec4 {α : Type*} (a b c d : α) : Fin 4 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d

/-- The hyperplane `∑ᵢ vᵢ pᵢ = t` in `ℝ⁴`. -/
def hyperplane4D (v : Pt4D) (t : ℝ) : Set Pt4D :=
  {p | (∑ i : Fin 4, v i * p i) = t}

/-- The open unit 4-cube `∏ᵢ (zᵢ, zᵢ + 1)` in `ℝ⁴`. -/
def OpenCube4D (z : Cell4D) : Set Pt4D :=
  {p | ∀ i : Fin 4, (z i : ℝ) < p i ∧ p i < (z i : ℝ) + 1}

/-- The hyperplane `v · x = t` cuts (meets the interior of) `OpenCube4D z`. -/
def Meets4D (v : Pt4D) (t : ℝ) (z : Cell4D) : Prop :=
  (hyperplane4D v t ∩ OpenCube4D z).Nonempty

/-- `v` is a nonzero normal vector in `ℝ⁴`. -/
def IsNormal4D (v : Pt4D) : Prop := v ≠ 0

/-- Embedding of `ℕ × ℕ × ℕ × ℕ` onto `Fin 4 → ℕ`. -/
def tupleToCell4D : (ℕ × ℕ × ℕ × ℕ) ↪ Cell4D where
  toFun q := vec4 q.1 q.2.1 q.2.2.1 q.2.2.2
  inj' _ _ heq :=
    Prod.ext (congrFun heq 0)
      (Prod.ext (congrFun heq 1) (Prod.ext (congrFun heq 2) (congrFun heq 3)))

/-- The `n⁴` open unit 4-cube indices `{0, …, n - 1}⁴` as `Fin 4 → ℕ`. -/
def cells4D (n : ℕ) : Finset Cell4D :=
  (range n ×ˢ range n ×ˢ range n ×ˢ range n).map tupleToCell4D

open Classical in
/-- Finite set of open unit 4-cubes of `[0, n]⁴` cut by `v · x = t`. -/
def cutSet4D (n : ℕ) (v : Pt4D) (t : ℝ) : Finset Cell4D :=
  (cells4D n).filter (Meets4D v t)

/-- Number of open unit 4-cubes of `[0, n]⁴` cut by `v · x = t`. -/
def cutCount4D (n : ℕ) (v : Pt4D) (t : ℝ) : ℕ := (cutSet4D n v t).card

/-- `N⁴(n)`: maximum number of open unit 4-cubes of `[0, n]⁴` cut by one hyperplane in `ℝ⁴`. -/
def maxCutCount4D (n : ℕ) : ℕ :=
  sSup {k | ∃ (v : Pt4D) (t : ℝ), IsNormal4D v ∧ cutCount4D n v t = k}

/-! ### Compared Theorems (43 total) -/

-- 1. Unconditional all-n ≥ 3 headline theorems (zero external certificates)

theorem theoremM_all_n_unconditional (n : ℕ) (hn : 3 ≤ n) :
    maxCutCount n = F n := by sorry

theorem barany_frankl_plus_two_refuted_all_n_unconditional (n : ℕ) (hn : 3 ≤ n) :
    maxCutCount n < F n + 2 := by sorry

theorem cutCount_le_F_all_n_isNormal (n : ℕ) (hn : 3 ≤ n)
    (a b c t : ℝ) (hv : IsNormal a b c) :
    cutCount n a b c t ≤ F n := by sorry

theorem cutCount_le_F_all_n_unconditional (n : ℕ) (hn : 3 ≤ n)
    (a b c t : ℝ) (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    cutCount n a b c t ≤ F n := by sorry

theorem theoremM_all_n_full_unconditional (n : ℕ) (hn : 3 ≤ n) :
    (∀ a b c t : ℝ, IsNormal a b c → cutCount n a b c t ≤ F n) ∧
    (∃ a b c t : ℝ, IsNormal a b c ∧ cutCount n a b c t = F n) := by sorry

-- 2. Unconditional analytic range n ≥ 33 (and retained n ≥ 700)

theorem theorem_A_upper_bound_ge_33 (n : ℕ) (hn : 33 ≤ n) :
    ∀ a b c t : ℝ, IsNormal a b c → cutCount n a b c t ≤ F n := by sorry

theorem theorem_A_ge_33 (n : ℕ) (hn : 33 ≤ n) (u w : ℝ)
    (hu : 0 < u) (hw : 0 < w) (hcone : u + 2 * w ≤ 3 * rad n) :
    D n ≤ B1 n u w + B2 n u w + B3 n u w ∨ (Even n ∧ inK ((n - 4) / 2) u w) := by sorry

theorem maxCutCount_eq_F_ge_700 (n : ℕ) (hn : 700 ≤ n) :
    maxCutCount n = F n := by sorry

theorem barany_frankl_plus_two_refuted_ge_700 (n : ℕ) (hn : 700 ≤ n) :
    maxCutCount n < F n + 2 := by sorry

theorem theoremM_ge_700 (n : ℕ) (hn : 700 ≤ n) :
    (∀ a b c t : ℝ, IsNormal a b c → cutCount n a b c t ≤ F n) ∧
    (∃ a b c t : ℝ, IsNormal a b c ∧ cutCount n a b c t = F n) := by sorry

theorem theorem_A_upper_bound_ge_700 (n : ℕ) (hn : 700 ≤ n) :
    ∀ a b c t : ℝ, IsNormal a b c → cutCount n a b c t ≤ F n := by sorry

theorem theorem_A_ge_700 (n : ℕ) (hn : 700 ≤ n) (u w : ℝ)
    (hu : 0 < u) (hw : 0 < w) (hcone : u + 2 * w ≤ 3 * rad n) :
    D n ≤ B1 n u w + B2 n u w + B3 n u w ∨ (Even n ∧ inK ((n - 4) / 2) u w) := by sorry

-- 3. Small-box closure (3 ≤ n ≤ 32) and exact boundary values

theorem maxCutCount_eq_F_3_to_32 (n : ℕ) (hn3 : 3 ≤ n) (hn32 : n ≤ 32) :
    maxCutCount n = F n := by sorry

theorem cutCount_le_F_3_to_32 (n : ℕ) (hn3 : 3 ≤ n) (hn32 : n ≤ 32) :
    ∀ a b c t : ℝ, IsNormal a b c → cutCount n a b c t ≤ F n := by sorry

theorem maxCutCount_ten : maxCutCount 10 = 230 := by sorry

theorem maxCutCount_five_and_six : maxCutCount 5 = 57 ∧ maxCutCount 6 = 82 := by sorry

theorem maxCutCount_one : maxCutCount 1 = 1 := by sorry

theorem maxCutCount_one_ne_F : maxCutCount 1 ≠ F 1 := by sorry

theorem maxCutCount_two : maxCutCount 2 = 7 := by sorry

theorem maxCutCount_two_ne_F : maxCutCount 2 ≠ F 2 := by sorry

theorem cutCount_two_unperturbed_central : cutCount 2 1 1 1 3 = 6 := by sorry

theorem maxCutCount_three : maxCutCount 3 = 19 ∧ maxCutCount 3 = F 3 := by sorry

theorem maxCutCount_four : maxCutCount 4 = 35 ∧ maxCutCount 4 = F 4 := by sorry

-- 4. Lower bound, universal upper bound, and parity/formula identities

theorem barany_frankl_lower_bound (n : ℕ) (hn : 3 ≤ n) :
    ∃ a b c t : ℝ, IsNormal a b c ∧ cutCount n a b c t = F n := by sorry

theorem F_le_maxCutCount (n : ℕ) (hn : 3 ≤ n) : F n ≤ maxCutCount n := by sorry

theorem theoremU_bound_all_ge_2 (n : ℕ) (hn : 2 ≤ n) (a b c t : ℝ) (hv : IsNormal a b c) :
    cutCount n a b c t ≤ Ubound n := by sorry

theorem D_eq_Tstar (n : ℕ) (hn : 3 ≤ n) :
    D n = Tstar n + if Even n then 1 else 0 := by sorry

lemma F_le_diag (n : ℕ) (hn : 3 ≤ n) : F n ≤ 3 * n ^ 2 - 3 * n + 1 := by sorry

theorem F_even (k : ℕ) (hk : 2 ≤ k) : F (2 * k) = 9 * k ^ 2 + 2 * k - 5 := by sorry

theorem F_odd (k : ℕ) (hk : 1 ≤ k) : F (2 * k + 1) = 9 * k ^ 2 + 11 * k - 1 := by sorry

theorem D_even (k : ℕ) (hk : 2 ≤ k) : D (2 * k) = 3 * k ^ 2 + 6 - 8 * k := by sorry

theorem D_odd (k : ℕ) (hk : 1 ≤ k) : D (2 * k + 1) = 3 * k ^ 2 + 2 - 5 * k := by sorry

theorem F_eq_mDiag_add_sub_three :
    mDiagFormula 2 = F 2 + 1 ∧
    ∀ n : ℕ, 3 ≤ n → F n = mDiagFormula n + (n - 3) := by sorry

-- 5. Core structural lemmas and vertex-arrangement soundness

theorem lemma_P_pairing_bound {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (α β : ℝ) (S : ℕ) :
    Gval p q (α + β) S ≤ Delta p q α + Delta p q β := by sorry

theorem lemma_C_coupling (c : ℕ) (hc : 1 ≤ c) (u w t : ℝ) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hne : (u, w) ≠ (0, 0)) (hK : inK c u w) :
    D (2 * c + 4) ≤ missedCount (2 * c + 4) u w t := by sorry

theorem lemma_H_vertex_principle (R1 : ℝ) (A : Finset AffForm)
    (hnd : ∀ ℓ ∈ A, NonDegen ℓ)
    (hU : sideU ∈ A) (hW : sideW ∈ A) (hT : sideTop R1 ∈ A)
    (f : ℝ × ℝ → ℕ)
    (hf : ∀ q₁ q₂ : ℝ × ℝ, inZone R1 q₁ → inZone R1 q₂ →
      (∀ ℓ ∈ A, 0 < evalForm ℓ q₁ → 0 < evalForm ℓ q₂) → f q₁ ≤ f q₂)
    {p : ℝ × ℝ} (hp : inZone R1 p) (hp0 : p ≠ (0, 0)) :
    ∃ v : ℝ × ℝ, IsVertex R1 A v ∧ v ≠ (0, 0) ∧ f v ≤ f p := by sorry

theorem prop_V_arr_verify_sound (n : ℕ) (hn : 16 ≤ n) (cfg : ArrVerifyCfg)
    (hpass : ArrVerifyPass n cfg) :
    ∀ a b c t : ℝ, IsNormal a b c → cutCount n a b c t ≤ F n := by sorry

-- 6. Digital geometry (Reveillès–Andres) and 2D exact law

theorem stdArithPlane_card_le_F_all_n_unconditional (n : ℕ) (hn : 3 ≤ n)
    (a b c : ℕ) (hS : 0 < a + b + c) (μ : ℤ) :
    ((cells n).filter (stdArithPlaneZ a b c μ)).card ≤ F n := by sorry

theorem cutSet_eq_stdArithPlaneZ_half (n a b c : ℕ) (hS : 0 < a + b + c) (m : ℤ) :
    cutSet n (a : ℝ) (b : ℝ) (c : ℝ) ((m : ℝ) + ((a + b + c : ℕ) : ℝ) - 1 / 2) =
      (cells n).filter (stdArithPlaneZ a b c m) := by sorry

theorem stdArithPlaneZ_iff_andresVoxel (a b c : ℕ) (m : ℤ) (z : Cell) :
    stdArithPlaneZ a b c m z ↔
      andresVoxelPlane (a : ℝ) (b : ℝ) (c : ℝ) ((m : ℝ) + ((a + b + c : ℕ) : ℝ)) z := by sorry

theorem maxCutCount2D_eq (n : ℕ) (hn : 1 ≤ n) : maxCutCount2D n = 2 * n - 1 := by sorry

theorem cutCount2D_witness (n : ℕ) (hn : 1 ≤ n) :
    ∃ a b t : ℝ, IsNormal2D a b ∧ cutCount2D n a b t = 2 * n - 1 := by sorry

-- 7. Four-dimensional exact optimum at n = 3

theorem maxCutCount4D_three : maxCutCount4D 3 = 63 := by sorry

end

end CheeseCutM
