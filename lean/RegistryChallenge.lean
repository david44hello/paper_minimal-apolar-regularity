/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Minimal Apolar Schemes Have Unbounded Regularity — Palomar Registry Challenge

Standalone Mathlib-only formalization of the three headline research theorems of
*Minimal Apolar Schemes Have Unbounded Regularity: Negative Answers to the
Bernardi--Oneto--Taufer (2024) Questions* (Dave Goel):

1. `Apolar071Registry.thm_1_1_main` (**Theorem 1.1**): Complete negative resolution of
   Bernardi--Oneto--Taufer Questions 1 and 2 (and AGATES Problem 4 and Problem 6, first
   question) for every degree `d ≥ 3`, exact cactus rank `cr(F_{k,m}^{(d)}) = k(m+2)` for
   `m > k³ + 11k² + 12k`, exact collinear support `S = {p₁, ..., p_k}` and local Artinian
   Gorenstein `(1, m, 1)` classification, universal regularity obstruction `reg(W) ≥ k - 1`
   (with the natural scheme `Z` satisfying `reg(Z) = max(2, k - 1)`, i.e., regularity `2`
   at `k = 2` where `k - 1 = 1` and attaining the lower bound `k - 1` for all `k ≥ 3`),
   strict uniqueness at `(3, 2)`, and for `k ≥ d + 1` a `(k-d)km`-dimensional syzygy vector
   space `K_d` together with an injective function from its `K`-points to ideals of minimal
   apolar schemes.
2. `Apolar071Registry.thm_1_2_d2_sharpness` (**Theorem 1.2**): Exact degree sharpness at
   `d ∈ {1, 2}`: every minimal apolar scheme satisfies `reg(W) ≤ d - 1 < d`.
3. `Apolar071Registry.thm_1_3_m2_collapse` (**Theorem 1.3**): Block-rank necessity at
   `m = 2, d = 3` (`k ≥ 5`): existence of a `3`-regular length-`4k` apolar scheme supported on
   only four collinear points `{p₁, p₂, p₃, p₄}`.
-/

@[expose] public section

namespace Apolar071Registry

universe u v w

variable {K : Type u} [Field K] {ι : Type v} [Fintype ι] [DecidableEq ι]

/-- Partial differentiation action of a dual monomial `Y^α` on `F ∈ K[X_a]`. -/
noncomputable def apolarMonomial (α : ι →₀ ℕ) (F : MvPolynomial ι K) : MvPolynomial ι K :=
  ∑ β ∈ F.support,
    if α ≤ β then
      MvPolynomial.monomial (β - α)
        (F.coeff β * ∏ a ∈ α.support, ((β a).descFactorial (α a) : K))
    else 0

/-- Partial differentiation pairing `h ∘ F` of `R = Sym(V*)` acting on `S = Sym(V)`. -/
noncomputable def apolarAct (h F : MvPolynomial ι K) : MvPolynomial ι K :=
  ∑ α ∈ h.support, h.coeff α • apolarMonomial α F

/-- An ideal `I ⊂ R` is apolar to `F ∈ S` if `h ∘ F = 0` for all `h ∈ I`. -/
def IsApolar (I : Ideal (MvPolynomial ι K)) (F : MvPolynomial ι K) : Prop :=
  ∀ h ∈ I, apolarAct h F = 0

/-- An ideal `I ⊂ R` is homogeneous if it contains every homogeneous component of its elements. -/
def IsHomogeneousIdeal (I : Ideal (MvPolynomial ι K)) : Prop :=
  ∀ f ∈ I, ∀ j : ℕ, MvPolynomial.homogeneousComponent j f ∈ I

/-- An ideal `I ⊂ R` is saturated with respect to the irrelevant ideal `R_+ = (Y_a : a ∈ ι)`. -/
def IsSaturated (I : Ideal (MvPolynomial ι K)) : Prop :=
  ∀ h : MvPolynomial ι K, (∀ a : ι, ∃ t : ℕ, MvPolynomial.X a ^ t * h ∈ I) → h ∈ I

/-- Degree-`j` homogeneous slice `I_j = I ∩ R_j` as a `K`-subspace of `R_j`. -/
noncomputable def idealDeg (I : Ideal (MvPolynomial ι K)) (j : ℕ) :
    Submodule K (MvPolynomial.homogeneousSubmodule ι K j) :=
  (I.restrictScalars K).comap (MvPolynomial.homogeneousSubmodule ι K j).subtype

/-- Hilbert function `HF_W(j) = dim_K (R / I)_j`. -/
noncomputable def hilbertFn (I : Ideal (MvPolynomial ι K)) (j : ℕ) : ℕ :=
  Module.finrank K ((MvPolynomial.homogeneousSubmodule ι K j) ⧸ idealDeg I j)

/-- A saturated homogeneous ideal defines a nonempty `0`-dimensional closed subscheme of `ℙ(V)`
iff its Hilbert function is eventually a positive constant `L = len(W) ≥ 1`. -/
def IsZeroDimScheme (I : Ideal (MvPolynomial ι K)) : Prop :=
  IsHomogeneousIdeal I ∧ IsSaturated I ∧
  ∃ L N : ℕ, 0 < L ∧ ∀ j : ℕ, N ≤ j → hilbertFn I j = L

/-- Length `len(W)` of a `0`-dimensional scheme `W = Proj(R / I)`. -/
noncomputable def schemeLen (I : Ideal (MvPolynomial ι K)) : ℕ :=
  sInf {L : ℕ | 0 < L ∧ ∃ N : ℕ, ∀ j : ℕ, N ≤ j → hilbertFn I j = L}

/-- Cohomology dimension `h¹(ℙ(V), I_W(j)) = len(W) - HF_W(j)` for `j ≥ 0`. -/
noncomputable def h1IdealSheaf (I : Ideal (MvPolynomial ι K)) (j : ℕ) : ℕ :=
  schemeLen I - hilbertFn I j

/-- Regularity `reg(W) = min {i ∈ ℕ : HF_W(i) = len(W)}`. -/
noncomputable def schemeReg (I : Ideal (MvPolynomial ι K)) : ℕ :=
  sInf {i : ℕ | hilbertFn I i = schemeLen I}

/-- Cactus rank `cr(F)`: minimum length of a nonempty `0`-dimensional scheme apolar to `F`. -/
noncomputable def cactusRank (F : MvPolynomial ι K) : ℕ :=
  sInf {L : ℕ | ∃ I : Ideal (MvPolynomial ι K), IsZeroDimScheme I ∧ IsApolar I F ∧ schemeLen I = L}

/-- `I = I(W)` is a minimal apolar scheme evincing the cactus rank of `F`. -/
def IsMinimalApolar (I : Ideal (MvPolynomial ι K)) (F : MvPolynomial ι K) : Prop :=
  IsZeroDimScheme I ∧ IsApolar I F ∧ schemeLen I = cactusRank F

/-- Projective point `[v] ∈ ℙ(V)` (`v ≠ 0`) belongs to `Supp(W)`. -/
def InSupport (I : Ideal (MvPolynomial ι K)) (v : ι → K) : Prop :=
  v ≠ 0 ∧ ∀ h ∈ I, MvPolynomial.eval v h = 0

/-- A `0`-dimensional scheme supported exclusively at the single projective point `[v]`. -/
def IsLocalSchemeAt (I : Ideal (MvPolynomial ι K)) (v : ι → K) : Prop :=
  IsZeroDimScheme I ∧ ∀ w : ι → K, InSupport I w ↔ ∃ c : K, c ≠ 0 ∧ w = c • v

/-- Local Artinian Hilbert function `dim_K (m^t / m^{t+1})` of a local `K`-algebra `(A, m)`. -/
noncomputable def localHilbFn (K : Type u) (A : Type w) [Field K] [CommRing A] [Algebra K A]
    (m : Ideal A) (t : ℕ) : ℕ :=
  Module.finrank K
    ((m ^ t).restrictScalars K ⧸
      ((m ^ (t + 1)).restrictScalars K).comap ((m ^ t).restrictScalars K).subtype)

/-- Local Artinian Gorenstein classification of a local component at `[v]` with exact length
`d_m + 2` and local Artinian Hilbert function `(1, d_m, 1)` (socle dimension `1`, `m³ = 0`). -/
def IsLocalGorenstein1m1 (I : Ideal (MvPolynomial ι K)) (v : ι → K) (d_m : ℕ) : Prop :=
  ∀ y₀ : MvPolynomial ι K, y₀ ∈ MvPolynomial.homogeneousSubmodule ι K 1 →
    MvPolynomial.eval v y₀ = 1 →
    let A := MvPolynomial ι K ⧸ (I ⊔ Ideal.span {y₀ - 1})
    ∃ (_ : IsLocalRing A),
      let mA := IsLocalRing.maximalIdeal A
      Module.finrank K A = d_m + 2 ∧
      Module.finrank K (((⊥ : Ideal A).colon mA ⊓ mA).restrictScalars K) = 1 ∧
      localHilbFn K A mA 0 = 1 ∧
      localHilbFn K A mA 1 = d_m ∧
      localHilbFn K A mA 2 = 1 ∧
      mA ^ 3 = ⊥

/-- Variable index set for `V = P ⊕ ⨁_{r=1}^k U_r`. -/
abbrev VarIdx (k m : ℕ) : Type := Fin 2 ⊕ (Fin k × Fin m)

/-- A family of vectors is nonzero and pairwise non-proportional. -/
def PairwiseNonProp {α β : Type*} (L : α → β → K) : Prop :=
  (∀ r, L r ≠ 0) ∧ (∀ r s, r ≠ s → ∀ c : K, L r ≠ c • L s)

/-- Linear form `L₀ X₀ + L₁ X₁ ∈ P`. -/
noncomputable def linForm {k m : ℕ} (L : Fin 2 → K) : MvPolynomial (VarIdx k m) K :=
  MvPolynomial.C (L 0) * MvPolynomial.X (Sum.inl 0) +
    MvPolynomial.C (L 1) * MvPolynomial.X (Sum.inl 1)

/-- Coordinate vector of `[L] ∈ L = ℙ(P) ⊂ ℙ(V)`. -/
def pointVec {k m : ℕ} (L : Fin 2 → K) : VarIdx k m → K :=
  Sum.elim L (fun _ => 0)

/-- Nondegenerate quadratic block `Q_r = ∑_{i=1}^m U_{r,i}²`. -/
noncomputable def quadBlock {k m : ℕ} (r : Fin k) : MvPolynomial (VarIdx k m) K :=
  ∑ i : Fin m, MvPolynomial.X (Sum.inr (r, i)) ^ 2

/-- Explicit degree-`d` form `F_{k,m}^{(d)} = ∑_{r=1}^k L_r^{d-2} Q_r`. -/
noncomputable def formF {k m : ℕ} (d : ℕ) (L : Fin k → Fin 2 → K) :
    MvPolynomial (VarIdx k m) K :=
  ∑ r : Fin k, linForm (L r) ^ (d - 2) * quadBlock r

/-- Dual linear form `μ = L₁ Y₀ - L₀ Y₁ ∈ P* \ {0}` with `μ ∘ L = 0`. -/
noncomputable def dualMu {k m : ℕ} (L : Fin 2 → K) : MvPolynomial (VarIdx k m) K :=
  MvPolynomial.C (L 1) * MvPolynomial.X (Sum.inl 0) -
    MvPolynomial.C (L 0) * MvPolynomial.X (Sum.inl 1)

/-- Saturated homogeneous ideal `I(Z_r)` of the `r`-th local `(1, m, 1)` component at `p_r`. -/
noncomputable def naturalIdealZr {k m : ℕ} (L : Fin 2 → K) (r : Fin k) :
    Ideal (MvPolynomial (VarIdx k m) K) :=
  Ideal.span (
    {dualMu L} ∪
    {f | ∃ (s : Fin k) (j : Fin m), s ≠ r ∧ f = MvPolynomial.X (Sum.inr (s, j))} ∪
    {f | ∃ (i j : Fin m), i ≠ j ∧
      f = MvPolynomial.X (Sum.inr (r, i)) * MvPolynomial.X (Sum.inr (r, j))} ∪
    {f | ∃ (i j : Fin m),
      f = MvPolynomial.X (Sum.inr (r, i)) ^ 2 - MvPolynomial.X (Sum.inr (r, j)) ^ 2} ∪
    {f | ∃ (i : Fin m), f = MvPolynomial.X (Sum.inr (r, i)) ^ 3}
  )

/-- Saturated homogeneous ideal `I(Z) = ⋂_{r=1}^k I(Z_r)` of the natural apolar scheme `Z`. -/
noncomputable def naturalIdealZ {k m : ℕ} (L : Fin k → Fin 2 → K) :
    Ideal (MvPolynomial (VarIdx k m) K) :=
  ⨅ r : Fin k, naturalIdealZr (L r) r

/-- Linear evaluation map `(w₁, ..., w_k) ↦ ∑_r L_r^{d-1} w_r` on `U^k`. -/
noncomputable def syzygyMap {k m : ℕ} (d : ℕ) (L : Fin k → Fin 2 → K) :
    (Fin k → Fin k × Fin m → K) →ₗ[K] (Fin k × Fin m → MvPolynomial (VarIdx k m) K) :=
  LinearMap.pi fun p =>
    (Fintype.linearCombination K (fun r : Fin k => linForm (m := m) (L r) ^ (d - 1))).comp
      (LinearMap.pi fun r =>
        (LinearMap.proj (R := K) (φ := fun _ : Fin k × Fin m => K) p).comp
          (LinearMap.proj (R := K) (φ := fun _ : Fin k => Fin k × Fin m → K) r))

/-- Syzygy vector space `K_d = {w ∈ U^k : ∑_r L_r^{d-1} w_r = 0}` of dimension `(k-d)km`. -/
noncomputable def syzygySpace {k m : ℕ} (d : ℕ) (L : Fin k → Fin 2 → K) :
    Submodule K (Fin k → Fin k × Fin m → K) :=
  LinearMap.ker (syzygyMap d L)

/-- **Theorem 1.1** (Complete Negative Resolution, Exact Cactus Rank, and Classification for All
`d ≥ 3`): for every algebraically closed field `K` of characteristic `0`, integers `d ≥ 3`,
`k ≥ 2`, `m > k³ + 11k² + 12k`, and pairwise non-proportional nonzero linear forms
`L₁, ..., L_k ∈ P`:
(1) `cr(F_{k,m}^{(d)}) = k(m + 2)`;
(2) every minimal apolar scheme `W` has `Supp(W) = {p₁, ..., p_k}` and decomposes as
    `I(W) = ⋂_r I(W_{p_r})` where each `W_{p_r}` is local Artinian Gorenstein of length `m + 2`
    and local Hilbert function `(1, m, 1)`;
(3) every minimal apolar scheme `W` satisfies `h¹(I_W(j)) ≥ max(0, k - j - 1)` for all `j ≥ 0`
    and `reg(W) ≥ k - 1` (the natural apolar scheme `Z` has `reg(Z) = max(2, k - 1)`:
    regularity `2` at `k = 2` where the lower bound `k - 1` is `1`, and attaining the
    lower bound `k - 1` for all `k ≥ 3`);
(4) for `k ≥ d + 2`, every minimal apolar scheme fails `d`-regularity (`reg(W) > d`);
(5) for `(d, k) = (3, 2)`, `Z` is the strictly unique minimal apolar scheme, while for `k ≥ d + 1`,
    the syzygy vector space `K_d` has dimension `(k - d)km` and there exists an injective function
    `Φ` from its `K`-points to ideals of minimal apolar schemes (constructed explicitly in
    `Apolar071.Proofs.NaturalSchemeAndSharpness` via `proof_thm_1_1_moduli_family`). -/
theorem thm_1_1_main
    {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {d k m : ℕ} (hd : 3 ≤ d) (hk : 2 ≤ k) (hm : k ^ 3 + 11 * k ^ 2 + 12 * k < m)
    (L : Fin k → Fin 2 → K) (hL : PairwiseNonProp L) :
    cactusRank (formF (m := m) d L) = k * (m + 2) ∧
    (∀ I : Ideal (MvPolynomial (VarIdx k m) K),
      IsMinimalApolar I (formF (m := m) d L) →
      (∀ v, InSupport I v ↔ ∃ r : Fin k, ∃ c : K, c ≠ 0 ∧ v = c • pointVec (L r)) ∧
      (∃ comp : Fin k → Ideal (MvPolynomial (VarIdx k m) K),
        I = ⨅ r : Fin k, comp r ∧
        ∀ r : Fin k,
          IsLocalSchemeAt (comp r) (pointVec (L r)) ∧
          schemeLen (comp r) = m + 2 ∧
          IsLocalGorenstein1m1 (comp r) (pointVec (L r)) m) ∧
      (∀ j : ℕ, k - (j + 1) ≤ h1IdealSheaf I j) ∧
      k - 1 ≤ schemeReg I ∧
      (d + 2 ≤ k → d < schemeReg I)) ∧
    (IsMinimalApolar (naturalIdealZ (m := m) L) (formF (m := m) d L) ∧
      schemeReg (naturalIdealZ (m := m) L) = max 2 (k - 1)) ∧
    (d = 3 → k = 2 → ∀ I : Ideal (MvPolynomial (VarIdx k m) K),
      IsMinimalApolar I (formF (m := m) d L) → I = naturalIdealZ (m := m) L) ∧
    (d + 1 ≤ k →
      Module.finrank K (syzygySpace (m := m) d L) = (k - d) * k * m ∧
      ∃ Φ : syzygySpace (m := m) d L → Ideal (MvPolynomial (VarIdx k m) K),
        Function.Injective Φ ∧
        ∀ w : syzygySpace (m := m) d L, IsMinimalApolar (Φ w) (formF (m := m) d L)) :=
  sorry

/-- **Theorem 1.2** (Exact Degree Sharpness at `d ≤ 2`): for every algebraically closed field `K`
of characteristic `0`, finite variable set `ι`, degree `d ∈ {1, 2}`, and nonzero form `F ∈ S_d`,
every minimal apolar scheme `W` of `F` satisfies `reg(W) ≤ d - 1 < d`. -/
theorem thm_1_2_d2_sharpness
    {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (hd : d = 1 ∨ d = 2)
    (F : MvPolynomial ι K) (hFdeg : F ∈ MvPolynomial.homogeneousSubmodule ι K d) (hFne : F ≠ 0)
    (I : Ideal (MvPolynomial ι K)) (hI : IsMinimalApolar I F) :
    schemeReg I ≤ d - 1 ∧ schemeReg I < d :=
  sorry

/-- **Theorem 1.3** (Failure of Length-`4k` Support-Forcing and Universal Irregularity at
`m = 2, d = 3`): for every `k ≥ 5` and pairwise non-proportional nonzero linear forms
`L₁, ..., L_k ∈ P`, the cubic `F_{k,2}^{(3)}` admits a `3`-regular apolar scheme `W` of exact
length `4k` supported exclusively on the four collinear points `{p₁, p₂, p₃, p₄}`. -/
theorem thm_1_3_m2_collapse
    {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {k : ℕ} (hk : 5 ≤ k)
    (L : Fin k → Fin 2 → K) (hL : PairwiseNonProp L) :
    ∃ I : Ideal (MvPolynomial (VarIdx k 2) K),
      IsZeroDimScheme I ∧
      IsApolar I (formF (m := 2) 3 L) ∧
      schemeLen I = 4 * k ∧
      schemeReg I ≤ 3 ∧
      (∀ v, InSupport I v ↔
        ∃ r : Fin k, r.val < 4 ∧ ∃ c : K, c ≠ 0 ∧ v = c • pointVec (L r)) :=
  sorry

end Apolar071Registry

end
