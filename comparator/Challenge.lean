/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Apolar071.Defs.Counterexample
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Full 11-Declaration Minimal-Mode Comparator Challenge (`Apolar071`)

Imports only `Apolar071.Defs.*` and Mathlib, mirroring all 11 declarations of
`Apolar071/Paper/Statements.lean` verbatim with open `sorry` placeholders.
-/

@[expose] public section

namespace Apolar071

universe u v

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

theorem thm_1_2_d2_sharpness
    {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (hd : d = 1 ∨ d = 2)
    (F : MvPolynomial ι K) (hFdeg : F ∈ MvPolynomial.homogeneousSubmodule ι K d) (hFne : F ≠ 0)
    (I : Ideal (MvPolynomial ι K)) (hI : IsMinimalApolar I F) :
    schemeReg I ≤ d - 1 ∧ schemeReg I < d :=
  sorry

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

theorem lem_2_1_natural_Z
    {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {d k m : ℕ} (hd : 3 ≤ d) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (L : Fin k → Fin 2 → K) (hL : PairwiseNonProp L) :
    (∀ r : Fin k,
      IsLocalSchemeAt (naturalIdealZr (m := m) (L r) r) (pointVec (L r)) ∧
      schemeLen (naturalIdealZr (m := m) (L r) r) = m + 2 ∧
      IsLocalGorenstein1m1 (naturalIdealZr (m := m) (L r) r) (pointVec (L r)) m) ∧
    IsZeroDimScheme (naturalIdealZ (m := m) L) ∧
    schemeLen (naturalIdealZ (m := m) L) = k * (m + 2) ∧
    IsApolar (naturalIdealZ (m := m) L) (formF (m := m) d L) ∧
    cactusRank (formF (m := m) d L) ≤ k * (m + 2) ∧
    hilbertFn (naturalIdealZ (m := m) L) 0 = 1 ∧
    hilbertFn (naturalIdealZ (m := m) L) 1 = k * m + min k 2 ∧
    (∀ j : ℕ, 2 ≤ j → hilbertFn (naturalIdealZ (m := m) L) j = k * (m + 1) + min k (j + 1)) ∧
    schemeReg (naturalIdealZ (m := m) L) = max 2 (k - 1) :=
  sorry

theorem lem_2_2_subscheme
    {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {k m : ℕ} (hk : 1 ≤ k)
    (L : Fin k → Fin 2 → K) (hL : PairwiseNonProp L)
    (I : Ideal (MvPolynomial (VarIdx k m) K)) (hI : IsZeroDimScheme I)
    (hS : ∀ r : Fin k, InSupport I (pointVec (L r))) :
    (∀ j : ℕ, k - (j + 1) ≤ h1IdealSheaf I j) ∧ k - 1 ≤ schemeReg I :=
  sorry

theorem prop_2_3_reduction
    {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {d k m : ℕ} (hd : 4 ≤ d) (hk : 2 ≤ k) (hm : 1 ≤ m)
    (L : Fin k → Fin 2 → K) (hL : PairwiseNonProp L)
    (h3 :
      cactusRank (formF (m := m) 3 L) = k * (m + 2) ∧
      ∀ I : Ideal (MvPolynomial (VarIdx k m) K),
        IsMinimalApolar I (formF (m := m) 3 L) →
        (∀ v, InSupport I v ↔ ∃ r : Fin k, ∃ c : K, c ≠ 0 ∧ v = c • pointVec (L r)) ∧
        ∃ comp : Fin k → Ideal (MvPolynomial (VarIdx k m) K),
          I = ⨅ r : Fin k, comp r ∧
          ∀ r : Fin k,
            IsLocalSchemeAt (comp r) (pointVec (L r)) ∧
            schemeLen (comp r) = m + 2 ∧
            IsLocalGorenstein1m1 (comp r) (pointVec (L r)) m) :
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
      k - 1 ≤ schemeReg I) ∧
    (IsMinimalApolar (naturalIdealZ (m := m) L) (formF (m := m) d L) ∧
      schemeReg (naturalIdealZ (m := m) L) = max 2 (k - 1)) :=
  sorry

theorem lem_3_1_budget
    {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {L : Fin k → Fin 2 → K} (hL : PairwiseNonProp L)
    (D : CubicDecomp K m L) :
    (∀ q : D.idx, compUDim (D.Fcomp q) ≤ schemeLen (D.comp q)) ∧
    (∀ q : D.idx, OnLine (D.pt q) → 1 ≤ compSurplus (D.comp q) (D.Fcomp q)) ∧
    (⨆ q : D.idx, compUImage (D.Fcomp q)) = ⊤ ∧
    decompDbig D + decompOmega D + k * m = ∑ q : D.idx, schemeLen (D.comp q) ∧
    decompDbig D + decompOmega D ≤ 2 * k ∧
    (∀ q : D.idx,
      compUDim (D.Fcomp q) - decompOmega D ≤ Module.finrank K (privateAnn D q) ∧
      ∀ ξ ∈ privateAnn D q,
        apolarAct (linU ξ) (D.Fcomp q) = apolarAct (linU ξ) (formF (m := m) 3 L)) :=
  sorry

theorem lem_3_2_socle
    {K : Type u} [Field K] [CharZero K] [IsAlgClosed K] :
    (∀ {n c : ℕ} (M : Matrix (Fin n) (Fin n) K), M.IsSymm →
      ∀ (S : Submodule K (Fin n → K)), Module.finrank K S + c = n →
      M.rank ≤ Module.finrank K (LinearMap.range (M.toBilin'.restrict S)) + 2 * c) ∧
    (∀ {A : Type u} [CommRing A] [Algebra K A] [FiniteDimensional K A] [IsLocalRing A]
      (y : A), y ∈ IsLocalRing.maximalIdeal A →
      ∀ (Λ : A →ₗ[K] K) (lam : K) (a : A), a ∈ IsLocalRing.maximalIdeal A →
        ((∀ b ∈ IsLocalRing.maximalIdeal A, Λ ((1 + lam • y) * a * b) = 0) ↔
         (∀ b ∈ IsLocalRing.maximalIdeal A, Λ (a * b) = 0))) ∧
    (∀ {k m : ℕ}, 2 ≤ k → 1 ≤ m → ∀ {L : Fin k → Fin 2 → K}, PairwiseNonProp L →
      ∀ (D : CubicDecomp K m L) (q : D.idx) (x : Fin 2 → K),
        (OnLine (D.pt q) → (∃ x' : Fin 2 → K, hessianUMatrix (D.Fcomp q) x' ≠ 0) →
          2 ≤ schemeLen (D.comp q) ∧
          (hessianUMatrix (D.Fcomp q) x).rank ≤ schemeLen (D.comp q) - 2) ∧
        (¬ OnLine (D.pt q) →
          (hessianUMatrix (D.Fcomp q) x).rank ≤ schemeLen (D.comp q))) :=
  sorry

theorem lem_3_3_offline
    {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {L : Fin k → Fin 2 → K} (hL : PairwiseNonProp L)
    (D : CubicDecomp K m L) (q : D.idx) (hoff : ¬ OnLine (D.pt q)) :
    compUDim (D.Fcomp q) ≤ compSurplus (D.comp q) (D.Fcomp q) + 2 * decompOmega D + 5 :=
  sorry

theorem lem_3_4_s0
    {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {L : Fin k → Fin 2 → K} (hL : PairwiseNonProp L)
    (D : CubicDecomp K m L) :
    Module.finrank K ((Fin k × Fin m → K) ⧸ decompUbig D) ≤
      2 * decompOmega D ^ 2 + 5 * decompOmega D :=
  sorry

theorem lem_3_5_online
    {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {L : Fin k → Fin 2 → K} (hL : PairwiseNonProp L)
    (D : CubicDecomp K m L) (q : D.idx) (hon : OnLine (D.pt q)) :
    ((∀ s : Fin k, ∀ c : K, D.pt q ≠ c • pointVec (L s)) →
      compUDim (D.Fcomp q) + k ≤
        k * compSurplus (D.comp q) (D.Fcomp q) + (k + 1) * decompOmega D) ∧
    ((∃ s : Fin k, ∃ c : K, c ≠ 0 ∧ D.pt q = c • pointVec (L s)) →
      compUDim (D.Fcomp q) + (k - 1) ≤
        m + (k - 1) * compSurplus (D.comp q) (D.Fcomp q) + k * decompOmega D) :=
  sorry

end Apolar071

end
