/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Apolar071.Defs.Apolarity
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Explicit Counterexample Family `F_{k,m}^{(d)}`, Natural Scheme `Z`, and Cubic Decomposition Data

Definitions of the counterexample family `F_{k,m}^{(d)} = ∑_{r=1}^k L_r^{d-2} Q_r`, its
natural apolar scheme `Z = ⊔_{r=1}^k Z_r`, the syzygy moduli space `K_d`, the `(P, U)` Hessian
pencil `H_U(G)(x)`, and the local cubic decomposition invariants (`W_q^U`, `d_q^U`, `Δ(W_q)`,
`Ω`, `D_big`, `K_q^priv`).
-/

@[expose] public section

namespace Apolar071

universe u

variable {K : Type u} [Field K]

/-- Variable index set for `V = P ⊕ ⨁_{r=1}^k U_r`: `Sum.inl` indexes `P = span{X₀, X₁}`
and `Sum.inr (r, i)` indexes `U_{r,i}`. -/
abbrev VarIdx (k m : ℕ) : Type := Fin 2 ⊕ (Fin k × Fin m)

/-- A family of vectors `L : α → (β → K)` is nonzero and pairwise non-proportional. -/
def PairwiseNonProp {α β : Type*} (L : α → β → K) : Prop :=
  (∀ r, L r ≠ 0) ∧ (∀ r s, r ≠ s → ∀ c : K, L r ≠ c • L s)

/-- Linear form `L₀ X₀ + L₁ X₁ ∈ P ⊂ S₁` in `K[VarIdx k m]`. -/
noncomputable def linForm {k m : ℕ} (L : Fin 2 → K) : MvPolynomial (VarIdx k m) K :=
  MvPolynomial.C (L 0) * MvPolynomial.X (Sum.inl 0) +
    MvPolynomial.C (L 1) * MvPolynomial.X (Sum.inl 1)

/-- Coordinate vector of `[L] ∈ L = ℙ(P) ⊂ ℙ(V)` with zero `U`-coordinates. -/
def pointVec {k m : ℕ} (L : Fin 2 → K) : VarIdx k m → K :=
  Sum.elim L (fun _ => 0)

/-- Nondegenerate quadratic block `Q_r = ∑_{i=1}^m U_{r,i}² ∈ Sym²(U_r)`. -/
noncomputable def quadBlock {k m : ℕ} (r : Fin k) : MvPolynomial (VarIdx k m) K :=
  ∑ i : Fin m, MvPolynomial.X (Sum.inr (r, i)) ^ 2

/-- Explicit degree-`d` form `F_{k,m}^{(d)} = ∑_{r=1}^k L_r(X₀, X₁)^{d-2} Q_r`. -/
noncomputable def formF {k m : ℕ} (d : ℕ) (L : Fin k → Fin 2 → K) :
    MvPolynomial (VarIdx k m) K :=
  ∑ r : Fin k, linForm (L r) ^ (d - 2) * quadBlock r

/-- Dual linear form `μ = L₁ Y₀ - L₀ Y₁ ∈ P* \ {0}` satisfying `μ ∘ L = 0`. -/
noncomputable def dualMu {k m : ℕ} (L : Fin 2 → K) : MvPolynomial (VarIdx k m) K :=
  MvPolynomial.C (L 1) * MvPolynomial.X (Sum.inl 0) -
    MvPolynomial.C (L 0) * MvPolynomial.X (Sum.inl 1)

/-- Saturated homogeneous ideal `I(Z_r)` of the `r`-th local `(1, m, 1)` Gorenstein component
supported at `p_r = [L_r]`. -/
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

/-- Syzygy moduli vector space `K_d = {w ∈ U^k : ∑_r L_r^{d-1} w_r = 0}` of dimension `(k-d)km`. -/
noncomputable def syzygySpace {k m : ℕ} (d : ℕ) (L : Fin k → Fin 2 → K) :
    Submodule K (Fin k → Fin k × Fin m → K) :=
  LinearMap.ker (syzygyMap d L)

/-- Projection `π_U : S₁ → U` extracting the `U`-coordinates of a linear form. -/
noncomputable def projU {k m : ℕ} :
    MvPolynomial (VarIdx k m) K →ₗ[K] (Fin k × Fin m → K) :=
  LinearMap.pi fun p => MvPolynomial.lcoeff K (Finsupp.single (Sum.inr p) 1)

/-- `U`-image `W_q^U = π_U(Ess(F_q)) ⊆ U` of a cubic component `F_q`. -/
noncomputable def compUImage {k m : ℕ} (Fq : MvPolynomial (VarIdx k m) K) :
    Submodule K (Fin k × Fin m → K) :=
  (essentialSpace Fq).map projU

/-- Dimension `d_q^U = dim_K(W_q^U)`. -/
noncomputable def compUDim {k m : ℕ} (Fq : MvPolynomial (VarIdx k m) K) : ℕ :=
  Module.finrank K (compUImage Fq)

/-- Surplus `Δ(W_q) = len(W_q) - d_q^U`. -/
noncomputable def compSurplus {k m : ℕ} (Iq : Ideal (MvPolynomial (VarIdx k m) K))
    (Fq : MvPolynomial (VarIdx k m) K) : ℕ :=
  schemeLen Iq - compUDim Fq

/-- Symmetric `U`-Hessian pencil matrix `H_U(G)(x)_{p,q} = (x · V_p · V_q) ∘ G` evaluated at `0`. -/
noncomputable def hessianUMatrix {k m : ℕ} (G : MvPolynomial (VarIdx k m) K) (x : Fin 2 → K) :
    Matrix (Fin k × Fin m) (Fin k × Fin m) K :=
  Matrix.of fun p q =>
    MvPolynomial.constantCoeff
      (apolarAct
        ((MvPolynomial.C (x 0) * MvPolynomial.X (Sum.inl 0) +
          MvPolynomial.C (x 1) * MvPolynomial.X (Sum.inl 1)) *
          MvPolynomial.X (Sum.inr p) * MvPolynomial.X (Sum.inr q)) G)

/-- A point `v : VarIdx k m → K` lies on the collinear axis `L = ℙ(P)` iff all `U`-coordinates vanish. -/
def OnLine {k m : ℕ} (v : VarIdx k m → K) : Prop :=
  ∀ p : Fin k × Fin m, v (Sum.inr p) = 0

/-- Global cubic apolar decomposition `F_{k,m}^{(3)} = ∑_{q ∈ S_W} F_q` with `F_q ∈ I(W_q)_3^⊥`
and total length `≤ k(m + 2)`. -/
structure CubicDecomp (K : Type u) [Field K] {k : ℕ} (m : ℕ) (L : Fin k → Fin 2 → K) where
  idx : Type
  [fintypeIdx : Fintype idx]
  [decEqIdx : DecidableEq idx]
  pt : idx → (VarIdx k m → K)
  pt_nonprop : PairwiseNonProp pt
  comp : idx → Ideal (MvPolynomial (VarIdx k m) K)
  comp_local : ∀ q, IsLocalSchemeAt (comp q) (pt q)
  Fcomp : idx → MvPolynomial (VarIdx k m) K
  Fcomp_homog : ∀ q, Fcomp q ∈ MvPolynomial.homogeneousSubmodule (VarIdx k m) K 3
  Fcomp_apolar : ∀ q, IsApolar (comp q) (Fcomp q)
  Fcomp_ne_zero : ∀ q, Fcomp q ≠ 0
  Fcomp_sum : ∑ q, Fcomp q = formF 3 L
  total_len_le : ∑ q, schemeLen (comp q) ≤ k * (m + 2)

attribute [instance] CubicDecomp.fintypeIdx CubicDecomp.decEqIdx

/-- Overlap parameter `Ω = (∑_q d_q^U) - km` of a cubic decomposition. -/
noncomputable def decompOmega {k m : ℕ} {L : Fin k → Fin 2 → K} (D : CubicDecomp K m L) : ℕ :=
  (∑ q : D.idx, compUDim (D.Fcomp q)) - k * m

/-- Total positive surplus `D_big = ∑_{Δ(W_q) ≥ 1} Δ(W_q)` of a cubic decomposition. -/
noncomputable def decompDbig {k m : ℕ} {L : Fin k → Fin 2 → K} (D : CubicDecomp K m L) : ℕ :=
  ∑ q : D.idx, compSurplus (D.comp q) (D.Fcomp q)

/-- Private annihilator `K_q^priv = (∑_{q' ≠ q} W_{q'}^U)^⊥ ⊆ U*`. -/
noncomputable def privateAnn {k m : ℕ} {L : Fin k → Fin 2 → K} (D : CubicDecomp K m L)
    (q : D.idx) : Submodule K (Fin k × Fin m → K) :=
  LinearMap.ker (LinearMap.pi fun q' : {x : D.idx // x ≠ q} =>
    LinearMap.pi fun u : compUImage (D.Fcomp q'.1) =>
      Fintype.linearCombination K (u.1))

/-- Linear form in `U*` corresponding to a dual coordinate vector `ξ : Fin k × Fin m → K`. -/
noncomputable def linU {k m : ℕ} (ξ : Fin k × Fin m → K) : MvPolynomial (VarIdx k m) K :=
  ∑ p : Fin k × Fin m, MvPolynomial.C (ξ p) * MvPolynomial.X (Sum.inr p)

/-- Big-surplus `U`-subspace `U_big = ∑_{Δ(W_q) ≥ 1} W_q^U ⊆ U`. -/
noncomputable def decompUbig {k m : ℕ} {L : Fin k → Fin 2 → K} (D : CubicDecomp K m L) :
    Submodule K (Fin k × Fin m → K) :=
  ⨆ (q : D.idx) (_ : 1 ≤ compSurplus (D.comp q) (D.Fcomp q)), compUImage (D.Fcomp q)

end Apolar071

end
