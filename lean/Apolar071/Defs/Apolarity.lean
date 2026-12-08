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
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Apolarity, Zero-Dimensional Projective Schemes, Hilbert Functions, and Regularity

Core pure-Mathlib commutative-algebraic definitions for apolarity theory, cactus rank,
Castelnuovo--Mumford regularity (in the Bernardi--Oneto--Taufer convention), projective
support, and local Artinian Gorenstein classification of zero-dimensional schemes.
-/

@[expose] public section

namespace Apolar071

universe u v w

variable {K : Type u} [Field K] {ι : Type v} [Fintype ι] [DecidableEq ι]

/-- Partial differentiation action of a dual monomial `Y^α` on a polynomial `F ∈ K[X_a]`. -/
noncomputable def apolarMonomial (α : ι →₀ ℕ) (F : MvPolynomial ι K) : MvPolynomial ι K :=
  ∑ β ∈ F.support,
    if α ≤ β then
      MvPolynomial.monomial (β - α)
        (F.coeff β * ∏ a ∈ α.support, ((β a).descFactorial (α a) : K))
    else 0

/-- Partial differentiation pairing `h ∘ F` of `R = Sym(V*)` acting on `S = Sym(V)`. -/
noncomputable def apolarAct (h F : MvPolynomial ι K) : MvPolynomial ι K :=
  ∑ α ∈ h.support, h.coeff α • apolarMonomial α F

/-- An ideal `I ⊂ R` is apolar to `F ∈ S` if `I ⊆ Ann(F)`, i.e. `h ∘ F = 0` for all `h ∈ I`. -/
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

/-- Length `len(W)` of a `0`-dimensional scheme `W = Proj(R / I)`: the eventual constant value
of its Hilbert function. -/
noncomputable def schemeLen (I : Ideal (MvPolynomial ι K)) : ℕ :=
  sInf {L : ℕ | 0 < L ∧ ∃ N : ℕ, ∀ j : ℕ, N ≤ j → hilbertFn I j = L}

/-- Cohomology dimension `h¹(ℙ(V), I_W(j)) = len(W) - HF_W(j)` for `j ≥ 0`. -/
noncomputable def h1IdealSheaf (I : Ideal (MvPolynomial ι K)) (j : ℕ) : ℕ :=
  schemeLen I - hilbertFn I j

/-- Regularity `reg(W) = min {i ∈ ℕ : HF_W(i) = len(W)}` in the Bernardi--Oneto--Taufer
convention (`reg_CM(I_W) = reg(W) + 1`). -/
noncomputable def schemeReg (I : Ideal (MvPolynomial ι K)) : ℕ :=
  sInf {i : ℕ | hilbertFn I i = schemeLen I}

/-- Cactus rank `cr(F)`: minimum length of a nonempty `0`-dimensional scheme apolar to `F`. -/
noncomputable def cactusRank (F : MvPolynomial ι K) : ℕ :=
  sInf {L : ℕ | ∃ I : Ideal (MvPolynomial ι K), IsZeroDimScheme I ∧ IsApolar I F ∧ schemeLen I = L}

/-- `I = I(W)` is a minimal apolar scheme (evincing the cactus rank) of `F`. -/
def IsMinimalApolar (I : Ideal (MvPolynomial ι K)) (F : MvPolynomial ι K) : Prop :=
  IsZeroDimScheme I ∧ IsApolar I F ∧ schemeLen I = cactusRank F

/-- Projective point `[v] ∈ ℙ(V)` (`v ≠ 0`) belongs to the support `Supp(W)` of `I = I(W)`. -/
def InSupport (I : Ideal (MvPolynomial ι K)) (v : ι → K) : Prop :=
  v ≠ 0 ∧ ∀ h ∈ I, MvPolynomial.eval v h = 0

/-- A `0`-dimensional scheme `I = I(W_q)` supported exclusively at the single projective point `[v]`. -/
def IsLocalSchemeAt (I : Ideal (MvPolynomial ι K)) (v : ι → K) : Prop :=
  IsZeroDimScheme I ∧ ∀ w : ι → K, InSupport I w ↔ ∃ c : K, c ≠ 0 ∧ w = c • v

/-- Local Artinian Hilbert function `dim_K (m^t / m^{t+1})` of a local `K`-algebra `(A, m)`. -/
noncomputable def localHilbFn (K : Type u) (A : Type w) [Field K] [CommRing A] [Algebra K A]
    (m : Ideal A) (t : ℕ) : ℕ :=
  Module.finrank K
    ((m ^ t).restrictScalars K ⧸
      ((m ^ (t + 1)).restrictScalars K).comap ((m ^ t).restrictScalars K).subtype)

/-- Local Artinian Gorenstein classification of a local component `W_q` supported at `[v]` with
exact length `d_m + 2` and local Hilbert function `(1, d_m, 1)` (socle dimension `1`, `m³ = 0`),
expressed intrinsically over every dehomogenizing linear form `y₀ ∈ R₁` with `y₀(v) = 1`. -/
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

/-- Essential linear space `Ess(F) = span_K (R₂ ∘ F) ⊆ V` of a cubic form `F`. -/
noncomputable def essentialSpace (F : MvPolynomial ι K) : Submodule K (MvPolynomial ι K) :=
  Submodule.span K {g : MvPolynomial ι K | ∃ h ∈ MvPolynomial.homogeneousSubmodule ι K 2, apolarAct h F = g}

end Apolar071

end
