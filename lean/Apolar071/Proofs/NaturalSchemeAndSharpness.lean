/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Apolar071.Defs.Counterexample
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Natural Apolar Scheme `Z`, Moduli Family, Degree-`≤ 2` Sharpness, and `m = 2` Collapse (Lane B)

Proofs of Lemma 2.1 (`naturalIdealZ` saturation, apolarity, exact Hilbert function, and
regularity), Theorem 1.2 (exact degree sharpness at `d ∈ {1, 2}`), Theorem 1.3 (`m = 2, d = 3`
Lagrange rank-1 fold onto four collinear points), and the `(k-d)km`-dimensional affine moduli
family in Theorem 1.1(5).
-/

public section

namespace Apolar071

universe u v w

/-! ### Section 1: Apolarity Calculus & Homogeneous Scheme Helpers -/

section ApolarCalc

variable {K : Type u} [Field K] {ι : Type v}

private lemma weight1_eq_sum (α : ι →₀ ℕ) :
    Finsupp.weight (1 : ι → ℕ) α = α.sum fun _ n => n := by
  simp [Finsupp.weight_apply]

private lemma descFactorial_add (n a b : ℕ) :
    n.descFactorial (a + b) = n.descFactorial a * (n - a).descFactorial b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, Nat.descFactorial_succ, ih, Nat.descFactorial_succ, Nat.sub_sub]
    ring

private lemma weight1_eq_fintype_sum [Fintype ι] (α : ι →₀ ℕ) :
    Finsupp.weight (1 : ι → ℕ) α = ∑ a : ι, α a := by
  rw [weight1_eq_sum, Finsupp.sum_fintype _ _ (fun _ => rfl)]

private lemma weight1_add (α β : ι →₀ ℕ) :
    Finsupp.weight (1 : ι → ℕ) (α + β) =
      Finsupp.weight (1 : ι → ℕ) α + Finsupp.weight (1 : ι → ℕ) β :=
  map_add (Finsupp.weight (1 : ι → ℕ)) α β

private lemma isHomogeneous_smul {d : ℕ} {F : MvPolynomial ι K}
    (hF : F.IsHomogeneous d) (c : K) : (c • F).IsHomogeneous d := by
  rw [MvPolynomial.smul_eq_C_mul]
  simpa using (MvPolynomial.isHomogeneous_C ι c).mul hF

private lemma apolarMonomial_zero (α : ι →₀ ℕ) :
    apolarMonomial α (0 : MvPolynomial ι K) = 0 := by
  simp [apolarMonomial]

private lemma apolarMonomial_monomial (α β : ι →₀ ℕ) (c : K) :
    apolarMonomial α (MvPolynomial.monomial β c) =
      if α ≤ β then
        MvPolynomial.monomial (β - α)
          (c * ∏ a ∈ α.support, ((β a).descFactorial (α a) : K))
      else 0 := by
  classical
  by_cases hc : c = 0
  · subst hc
    simp [apolarMonomial]
  · unfold apolarMonomial
    have hsupp : (MvPolynomial.monomial β c).support = {β} := by
      ext x
      simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial, hc, eq_comm]
    rw [hsupp, Finset.sum_singleton, MvPolynomial.coeff_monomial, ite_eq_left rfl]

private lemma apolarMonomial_eq_sum_univ (α : ι →₀ ℕ) (F : MvPolynomial ι K) (s : Finset (ι →₀ ℕ))
    (hs : F.support ⊆ s) :
    apolarMonomial α F =
      ∑ β ∈ s,
        if α ≤ β then
          MvPolynomial.monomial (β - α)
            (F.coeff β * ∏ a ∈ α.support, ((β a).descFactorial (α a) : K))
        else 0 := by
  unfold apolarMonomial
  apply Finset.sum_subset hs
  intro β _ hβ
  have hc : F.coeff β = 0 := MvPolynomial.notMem_support_iff.mp hβ
  simp [hc]

private lemma apolarMonomial_add (α : ι →₀ ℕ) (F G : MvPolynomial ι K) :
    apolarMonomial α (F + G) = apolarMonomial α F + apolarMonomial α G := by
  classical
  let s := F.support ∪ G.support
  rw [apolarMonomial_eq_sum_univ α (F + G) s MvPolynomial.support_add,
      apolarMonomial_eq_sum_univ α F s Finset.subset_union_left,
      apolarMonomial_eq_sum_univ α G s Finset.subset_union_right,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  split_ifs
  · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul, map_add]
  · simp

private lemma apolarMonomial_smul (α : ι →₀ ℕ) (c : K) (F : MvPolynomial ι K) :
    apolarMonomial α (c • F) = c • apolarMonomial α F := by
  classical
  rw [apolarMonomial_eq_sum_univ α (c • F) F.support MvPolynomial.support_smul,
      apolarMonomial, Finset.smul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  split_ifs
  · rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc, MvPolynomial.smul_monomial, smul_eq_mul]
  · simp

private lemma apolarAct_eq_sum (h F : MvPolynomial ι K) (s : Finset (ι →₀ ℕ)) (hs : h.support ⊆ s) :
    apolarAct h F = ∑ α ∈ s, h.coeff α • apolarMonomial α F := by
  unfold apolarAct
  apply Finset.sum_subset hs
  intro α _ hα
  have hc : h.coeff α = 0 := MvPolynomial.notMem_support_iff.mp hα
  simp [hc]

private lemma apolarAct_zero_left (F : MvPolynomial ι K) : apolarAct 0 F = 0 := by
  simp [apolarAct]

private lemma apolarAct_zero_right (h : MvPolynomial ι K) : apolarAct h 0 = 0 := by
  simp [apolarAct, apolarMonomial_zero]

private lemma apolarAct_add_left (h₁ h₂ F : MvPolynomial ι K) :
    apolarAct (h₁ + h₂) F = apolarAct h₁ F + apolarAct h₂ F := by
  classical
  let s := h₁.support ∪ h₂.support
  rw [apolarAct_eq_sum (h₁ + h₂) F s MvPolynomial.support_add,
      apolarAct_eq_sum h₁ F s Finset.subset_union_left,
      apolarAct_eq_sum h₂ F s Finset.subset_union_right,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul]

private lemma apolarAct_smul_left (c : K) (h F : MvPolynomial ι K) :
    apolarAct (c • h) F = c • apolarAct h F := by
  classical
  rw [apolarAct_eq_sum (c • h) F h.support MvPolynomial.support_smul, apolarAct, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul]

private lemma apolarAct_add_right (h F G : MvPolynomial ι K) :
    apolarAct h (F + G) = apolarAct h F + apolarAct h G := by
  unfold apolarAct
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [apolarMonomial_add, smul_add]

private lemma apolarAct_sum_right {τ : Type*} (s : Finset τ) (h : MvPolynomial ι K)
    (f : τ → MvPolynomial ι K) :
    apolarAct h (∑ i ∈ s, f i) = ∑ i ∈ s, apolarAct h (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [apolarAct_zero_right]
  | insert a s ha ih => simp [Finset.sum_insert ha, apolarAct_add_right, ih]

private lemma apolarAct_sum_left {τ : Type*} (s : Finset τ) (f : τ → MvPolynomial ι K)
    (F : MvPolynomial ι K) :
    apolarAct (∑ i ∈ s, f i) F = ∑ i ∈ s, apolarAct (f i) F := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [apolarAct_zero_left]
  | insert a s ha ih => simp [Finset.sum_insert ha, apolarAct_add_left, ih]

private lemma apolarAct_monomial_left (α : ι →₀ ℕ) (c : K) (F : MvPolynomial ι K) :
    apolarAct (MvPolynomial.monomial α c) F = c • apolarMonomial α F := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [apolarAct_zero_left]
  · unfold apolarAct
    have hsupp : (MvPolynomial.monomial α c).support = {α} := by
      ext x
      simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial, hc, eq_comm]
    rw [hsupp, Finset.sum_singleton, MvPolynomial.coeff_monomial, ite_eq_left rfl]

private lemma apolarMonomial_sum (α : ι →₀ ℕ) {τ : Type*} (s : Finset τ)
    (f : τ → MvPolynomial ι K) :
    apolarMonomial α (∑ i ∈ s, f i) = ∑ i ∈ s, apolarMonomial α (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [apolarMonomial_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, apolarMonomial_add, ih]

private lemma prod_descFactorial_eq_univ [Fintype ι] (α β : ι →₀ ℕ) :
    (∏ a ∈ α.support, ((β a).descFactorial (α a) : K)) =
      ∏ a : ι, ((β a).descFactorial (α a) : K) := by
  apply Finset.prod_subset (Finset.subset_univ _)
  intro a _ ha
  have h0 : α a = 0 := Finsupp.notMem_support_iff.mp ha
  simp [h0]

private lemma apolarMonomial_comp [Fintype ι] (α β : ι →₀ ℕ) (F : MvPolynomial ι K) :
    apolarMonomial α (apolarMonomial β F) = apolarMonomial (α + β) F := by
  conv_lhs => arg 2; unfold apolarMonomial
  rw [apolarMonomial_sum]
  conv_rhs => unfold apolarMonomial
  refine Finset.sum_congr rfl fun γ _ => ?_
  by_cases hβ : β ≤ γ
  · simp only [hβ, ↓reduceIte, apolarMonomial_monomial]
    by_cases hα : α ≤ γ - β
    · have hαβ : α + β ≤ γ := by
        intro a
        have h1 := hα a
        have h2 := hβ a
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_tsub, Pi.sub_apply] at h1 ⊢
        omega
      simp only [hα, hαβ, ↓reduceIte]
      have hsub : γ - β - α = γ - (α + β) := by
        ext a; simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_add, Pi.add_apply]; omega
      rw [hsub]
      congr 1
      rw [mul_assoc, prod_descFactorial_eq_univ β γ, prod_descFactorial_eq_univ α (γ - β),
          prod_descFactorial_eq_univ (α + β) γ, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun a _ => ?_
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_add, Pi.add_apply]
      rw [← Nat.cast_mul, ← descFactorial_add, add_comm (β a) (α a)]
    · have hαβ : ¬ (α + β ≤ γ) := by
        intro h
        apply hα
        intro a
        have h1 := h a
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_tsub, Pi.sub_apply] at h1 ⊢
        omega
      simp [hα, hαβ]
  · have hαβ : ¬ (α + β ≤ γ) := fun h => hβ (le_trans le_add_self h)
    simp [hβ, hαβ, apolarMonomial_zero]

private lemma apolarAct_mul_left [Fintype ι] (h₁ h₂ F : MvPolynomial ι K) :
    apolarAct (h₁ * h₂) F = apolarAct h₁ (apolarAct h₂ F) := by
  induction h₁ using MvPolynomial.induction_on' with
  | monomial α c =>
    induction h₂ using MvPolynomial.induction_on' with
    | monomial β d =>
      rw [MvPolynomial.monomial_mul_monomial, apolarAct_monomial_left, apolarAct_monomial_left,
          apolarAct_monomial_left, apolarMonomial_smul, smul_smul, apolarMonomial_comp]
    | add p q ihp ihq =>
      rw [mul_add, apolarAct_add_left, apolarAct_add_left, apolarAct_add_right, ihp, ihq]
  | add p q ihp ihq =>
    rw [add_mul, apolarAct_add_left, apolarAct_add_left, ihp, ihq]

private lemma coeff_apolarMonomial_eq (α γ : ι →₀ ℕ) (F : MvPolynomial ι K) :
    (apolarMonomial α F).coeff γ =
      F.coeff (γ + α) * ∏ a ∈ α.support, (((γ + α) a).descFactorial (α a) : K) := by
  classical
  unfold apolarMonomial
  rw [MvPolynomial.coeff_sum]
  by_cases hmem : γ + α ∈ F.support
  · rw [Finset.sum_eq_single (γ + α)]
    · have hle : α ≤ γ + α := le_add_self
      have hsub : γ + α - α = γ := by
        ext a; simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_add, Pi.add_apply]; omega
      simp [hle, hsub]
    · intro β _ hne
      split_ifs with hle
      · rw [MvPolynomial.coeff_monomial, ite_eq_right]
        intro heq
        apply hne
        ext a
        have h1 := congrArg (fun f : ι →₀ ℕ => f a) heq
        have h2 := hle a
        simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_add, Pi.add_apply] at h1 ⊢
        omega
      · simp
    · intro habs; exact absurd hmem habs
  · have hc0 : F.coeff (γ + α) = 0 := MvPolynomial.notMem_support_iff.mp hmem
    rw [hc0, zero_mul]
    apply Finset.sum_eq_zero
    intro β _
    split_ifs with hle
    · rw [MvPolynomial.coeff_monomial, ite_eq_right]
      intro heq
      apply hmem
      have hβeq : β = γ + α := by
        ext a
        have h1 := congrArg (fun f : ι →₀ ℕ => f a) heq
        have h2 := hle a
        simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_add, Pi.add_apply] at h1 ⊢
        omega
      rwa [← hβeq]
    · simp

private lemma constantCoeff_apolarMonomial (α : ι →₀ ℕ) (F : MvPolynomial ι K) :
    MvPolynomial.constantCoeff (apolarMonomial α F) =
      F.coeff α * ∏ a ∈ α.support, ((α a).factorial : K) := by
  rw [MvPolynomial.constantCoeff_eq, coeff_apolarMonomial_eq, zero_add]
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Nat.descFactorial_self]

private lemma apolarMonomial_isHomogeneous {d j : ℕ} {α : ι →₀ ℕ} {F : MvPolynomial ι K}
    (hα : Finsupp.weight (1 : ι → ℕ) α = j) (hF : F.IsHomogeneous d) :
    (apolarMonomial α F).IsHomogeneous (d - j) := by
  intro γ hγ
  rw [coeff_apolarMonomial_eq] at hγ
  have hne : F.coeff (γ + α) ≠ 0 := left_ne_zero_of_mul hγ
  have hsum : Finsupp.weight (1 : ι → ℕ) (γ + α) = d := hF hne
  rw [weight1_add, hα] at hsum
  omega

private lemma apolarAct_isHomogeneous {d j : ℕ} {h F : MvPolynomial ι K}
    (hh : h.IsHomogeneous j) (hF : F.IsHomogeneous d) :
    (apolarAct h F).IsHomogeneous (d - j) := by
  unfold apolarAct
  apply MvPolynomial.IsHomogeneous.sum
  intro α hα
  have hαdeg : Finsupp.weight (1 : ι → ℕ) α = j := hh (MvPolynomial.mem_support_iff.mp hα)
  exact isHomogeneous_smul (apolarMonomial_isHomogeneous hαdeg hF) _

private lemma apolarAct_eq_zero_of_gt [Fintype ι] {d j : ℕ} {h F : MvPolynomial ι K}
    (hh : h.IsHomogeneous j) (hF : F.IsHomogeneous d) (hgt : d < j) :
    apolarAct h F = 0 := by
  unfold apolarAct
  apply Finset.sum_eq_zero
  intro α hα
  have hαdeg : Finsupp.weight (1 : ι → ℕ) α = j := hh (MvPolynomial.mem_support_iff.mp hα)
  have hzero : apolarMonomial α F = 0 := by
    unfold apolarMonomial
    apply Finset.sum_eq_zero
    intro β hβ
    have hβdeg : Finsupp.weight (1 : ι → ℕ) β = d := hF (MvPolynomial.mem_support_iff.mp hβ)
    rw [ite_eq_right]
    intro hle
    have hsum_le : Finsupp.weight (1 : ι → ℕ) α ≤ Finsupp.weight (1 : ι → ℕ) β := by
      rw [weight1_eq_fintype_sum, weight1_eq_fintype_sum]
      exact Finset.sum_le_sum fun a _ => hle a
    omega
  simp [hzero]

private lemma isApolar_of_deg_d [Fintype ι] [CharZero K] {d : ℕ} {I : Ideal (MvPolynomial ι K)}
    (hIhom : IsHomogeneousIdeal I) {F : MvPolynomial ι K}
    (hF : F ∈ MvPolynomial.homogeneousSubmodule ι K d)
    (hdeg : ∀ h ∈ MvPolynomial.homogeneousSubmodule ι K d, h ∈ I →
      MvPolynomial.constantCoeff (apolarAct h F) = 0) :
    IsApolar I F := by
  classical
  intro h hh
  rw [← MvPolynomial.sum_homogeneousComponent h, apolarAct_sum_left]
  apply Finset.sum_eq_zero
  intro j _
  set hj := MvPolynomial.homogeneousComponent j h
  have hj_hom : hj.IsHomogeneous j := MvPolynomial.homogeneousComponent_isHomogeneous j h
  have hj_mem : hj ∈ I := hIhom h hh j
  by_cases hgt : d < j
  · exact apolarAct_eq_zero_of_gt hj_hom hF hgt
  · push Not at hgt
    set G := apolarAct hj F
    have hG_hom : G.IsHomogeneous (d - j) := apolarAct_isHomogeneous hj_hom hF
    ext γ
    rw [AddMonoidAlgebra.coeff_zero]
    by_cases hγdeg : Finsupp.weight (1 : ι → ℕ) γ = d - j
    · have hmon_hom : (MvPolynomial.monomial γ (1 : K) * hj).IsHomogeneous d := by
        have h1 : (MvPolynomial.monomial γ (1 : K)).IsHomogeneous (d - j) := by
          intro δ hδ
          rw [MvPolynomial.coeff_monomial] at hδ
          split_ifs at hδ with hEq
          · rwa [← hEq]
          · exact absurd rfl hδ
        have h2 := h1.mul hj_hom
        rwa [Nat.sub_add_cancel hgt] at h2
      have hmon_mem : MvPolynomial.monomial γ (1 : K) * hj ∈ I := I.mul_mem_left _ hj_mem
      have h0 := hdeg _ hmon_hom hmon_mem
      rw [apolarAct_mul_left, apolarAct_monomial_left, one_smul,
          constantCoeff_apolarMonomial] at h0
      have hprod_ne : (∏ a ∈ γ.support, ((γ a).factorial : K)) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro a _
        exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      exact (mul_eq_zero.mp h0).resolve_right hprod_ne
    · by_contra hne
      exact hγdeg (hG_hom hne)

private lemma isHomogeneousIdeal_iInf {τ : Type*} (I : τ → Ideal (MvPolynomial ι K))
    (h : ∀ r, IsHomogeneousIdeal (I r)) :
    IsHomogeneousIdeal (⨅ r, I r) := by
  intro f hf j
  rw [Ideal.mem_iInf] at hf ⊢
  exact fun r => h r f (hf r) j

private lemma isSaturated_iInf {τ : Type*} (I : τ → Ideal (MvPolynomial ι K))
    (h : ∀ r, IsSaturated (I r)) :
    IsSaturated (⨅ r, I r) := by
  intro f hf
  rw [Ideal.mem_iInf]
  intro r
  apply h r
  intro a
  obtain ⟨t, ht⟩ := hf a
  exact ⟨t, Ideal.mem_iInf.mp ht r⟩

private lemma isApolar_iInf_sum {τ : Type*} [Fintype τ]
    (I : τ → Ideal (MvPolynomial ι K)) (F : τ → MvPolynomial ι K)
    (h : ∀ r, IsApolar (I r) (F r)) :
    IsApolar (⨅ r, I r) (∑ r, F r) := by
  intro f hf
  rw [apolarAct_sum_right]
  exact Finset.sum_eq_zero fun r _ => h r f (Ideal.mem_iInf.mp hf r)

private lemma isZeroDimScheme_and_len {I : Ideal (MvPolynomial ι K)}
    (hhom : IsHomogeneousIdeal I) (hsat : IsSaturated I)
    {L N : ℕ} (hLpos : 0 < L) (hconst : ∀ j, N ≤ j → hilbertFn I j = L) :
    IsZeroDimScheme I ∧ schemeLen I = L := by
  refine ⟨⟨hhom, hsat, L, N, hLpos, hconst⟩, ?_⟩
  have hset : {L' : ℕ | 0 < L' ∧ ∃ N' : ℕ, ∀ j, N' ≤ j → hilbertFn I j = L'} = {L} := by
    ext L'
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, N', hN'⟩
      have h1 := hconst (max N N') (le_max_left N N')
      have h2 := hN' (max N N') (le_max_right N N')
      omega
    · rintro rfl
      exact ⟨hLpos, N, hconst⟩
  rw [schemeLen, hset, csInf_singleton]

private lemma schemeReg_eq_of {I : Ideal (MvPolynomial ι K)} {r : ℕ}
    (hr : hilbertFn I r = schemeLen I)
    (hlt : ∀ j < r, hilbertFn I j ≠ schemeLen I) :
    schemeReg I = r := by
  unfold schemeReg
  apply le_antisymm
  · exact Nat.sInf_le hr
  · exact le_csInf ⟨r, hr⟩ fun j hj => by
      by_contra h
      push Not at h
      exact hlt j h hj

private lemma schemeReg_le_of {I : Ideal (MvPolynomial ι K)} {r : ℕ}
    (hr : hilbertFn I r = schemeLen I) :
    schemeReg I ≤ r :=
  Nat.sInf_le hr

/-! ### Section 2: Graded Evaluation Engine `gradedEval` -/

private noncomputable def gradedEval (K : Type u) [Field K] {A : Type w} [CommRing A] [Algebra K A]
    (f : ι → A) : MvPolynomial ι K →ₐ[K] Polynomial A :=
  MvPolynomial.aeval fun a => Polynomial.C (f a) * Polynomial.X

private noncomputable def evalA (K : Type u) [Field K] {A : Type w} [CommRing A] [Algebra K A]
    (f : ι → A) : MvPolynomial ι K →ₐ[K] A :=
  MvPolynomial.aeval f

private noncomputable def kerGradedEval (K : Type u) [Field K] {A : Type w} [CommRing A] [Algebra K A]
    (f : ι → A) : Ideal (MvPolynomial ι K) :=
  RingHom.ker (gradedEval K f).toRingHom

private lemma gradedEval_monomial {A : Type w} [CommRing A] [Algebra K A]
    (f : ι → A) (α : ι →₀ ℕ) (c : K) :
    gradedEval K f (MvPolynomial.monomial α c) =
      Polynomial.C (evalA K f (MvPolynomial.monomial α c)) *
        Polynomial.X ^ (Finsupp.weight (1 : ι → ℕ) α) := by
  classical
  simp only [gradedEval, evalA, MvPolynomial.aeval_monomial]
  have hprod : (Finsupp.prod α fun a n => (Polynomial.C (f a) * Polynomial.X) ^ n) =
      Polynomial.C (Finsupp.prod α fun a n => f a ^ n) *
        Polynomial.X ^ (Finsupp.weight (1 : ι → ℕ) α) := by
    rw [weight1_eq_sum]
    simp only [Finsupp.prod, Finsupp.sum]
    have hsplit : (∏ a ∈ α.support, (Polynomial.C (f a) * Polynomial.X) ^ α a) =
        (∏ a ∈ α.support, Polynomial.C (f a ^ α a)) * (∏ a ∈ α.support, Polynomial.X ^ α a) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [mul_pow, ← map_pow]
    rw [hsplit, ← map_prod, Finset.prod_pow_eq_pow_sum]
  rw [hprod, ← mul_assoc]
  have halg : (algebraMap K (Polynomial A) c) = Polynomial.C (algebraMap K A c) := rfl
  rw [halg, ← Polynomial.C_mul]

private lemma gradedEval_isHomogeneous {A : Type w} [CommRing A] [Algebra K A]
    (f : ι → A) {j : ℕ} {h : MvPolynomial ι K} (hh : h.IsHomogeneous j) :
    gradedEval K f h = Polynomial.C (evalA K f h) * Polynomial.X ^ j := by
  rw [h.as_sum, map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hdeg : Finsupp.weight (1 : ι → ℕ) α = j := hh (MvPolynomial.mem_support_iff.mp hα)
  rw [gradedEval_monomial, hdeg]

private lemma gradedEval_coeff {A : Type w} [CommRing A] [Algebra K A]
    (f : ι → A) (h : MvPolynomial ι K) (j : ℕ) :
    (gradedEval K f h).coeff j = evalA K f (MvPolynomial.homogeneousComponent j h) := by
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent h]
  rw [map_sum, Polynomial.finsetSum_coeff]
  by_cases hj : j ∈ Finset.range (h.totalDegree + 1)
  · rw [Finset.sum_eq_single j]
    · rw [gradedEval_isHomogeneous f (MvPolynomial.homogeneousComponent_isHomogeneous j h),
          Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
    · intro i _ hne
      rw [gradedEval_isHomogeneous f (MvPolynomial.homogeneousComponent_isHomogeneous i h),
          Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hne)]
    · intro habs; exact absurd hj habs
  · have h0 : MvPolynomial.homogeneousComponent j h = 0 := by
      apply MvPolynomial.homogeneousComponent_eq_zero
      simp only [Finset.mem_range, not_lt] at hj
      omega
    rw [h0, map_zero]
    apply Finset.sum_eq_zero
    intro i hi
    have hne : j ≠ i := by
      intro heq; subst heq; exact hj hi
    rw [gradedEval_isHomogeneous f (MvPolynomial.homogeneousComponent_isHomogeneous i h),
        Polynomial.coeff_C_mul_X_pow, ite_eq_right hne]

private lemma mem_kerGradedEval_iff {A : Type w} [CommRing A] [Algebra K A]
    (f : ι → A) (h : MvPolynomial ι K) :
    h ∈ kerGradedEval K f ↔
      ∀ j : ℕ, evalA K f (MvPolynomial.homogeneousComponent j h) = 0 := by
  rw [kerGradedEval, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.ext_iff]
  simp_rw [gradedEval_coeff, Polynomial.coeff_zero]

private lemma isHomogeneousIdeal_kerGradedEval {A : Type w} [CommRing A] [Algebra K A]
    (f : ι → A) :
    IsHomogeneousIdeal (kerGradedEval K f) := by
  intro h hh j
  rw [mem_kerGradedEval_iff] at hh ⊢
  intro i
  by_cases hij : i = j
  · subst hij
    rw [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.homogeneousComponent_isHomogeneous i h),
        ite_eq_left rfl]
    exact hh i
  · rw [MvPolynomial.homogeneousComponent_eq_zero' i _ (fun d hd => by
      have hdeg := MvPolynomial.homogeneousComponent_isHomogeneous j h (MvPolynomial.mem_support_iff.mp hd)
      rw [weight1_eq_sum] at hdeg
      intro hdi
      exact hij (hdi.symm.trans hdeg))]
    exact map_zero _

private lemma isSaturated_kerGradedEval {A : Type w} [CommRing A] [Algebra K A]
    (f : ι → A) {a₀ : ι} (hu : IsUnit (f a₀)) :
    IsSaturated (kerGradedEval K f) := by
  intro h hh
  obtain ⟨t, ht⟩ := hh a₀
  rw [kerGradedEval, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow] at ht
  rw [kerGradedEval, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have hX : gradedEval K f (MvPolynomial.X a₀) = Polynomial.C (f a₀) * Polynomial.X := by
    simp [gradedEval]
  rw [hX, mul_pow, ← map_pow, mul_assoc] at ht
  obtain ⟨u, hu'⟩ := hu
  ext n
  have hcoeff := congrArg (fun p : Polynomial A => p.coeff (n + t)) ht
  rw [Polynomial.coeff_zero, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul'] at hcoeff
  have hle : t ≤ n + t := Nat.le_add_left t n
  rw [ite_eq_left hle, Nat.add_sub_cancel] at hcoeff
  have h0 : (u : A) ^ t * (gradedEval K f h).coeff n = 0 := by rwa [hu']
  have h1 := congrArg (fun x => ((u⁻¹ : Aˣ) : A) ^ t * x) h0
  simp only [mul_zero, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul] at h1
  simpa using h1

private lemma hilbertFn_iInf_kerGradedEval {τ : Type*} [Fintype τ]
    {A : Type w} [CommRing A] [Algebra K A] [FiniteDimensional K A]
    (f : τ → ι → A) (j : ℕ) :
    hilbertFn (⨅ r : τ, kerGradedEval K (f r)) j =
      Module.finrank K (LinearMap.range
        (LinearMap.pi fun r : τ =>
          (evalA K (f r)).toLinearMap.comp (MvPolynomial.homogeneousSubmodule ι K j).subtype)) := by
  set I := ⨅ r : τ, kerGradedEval K (f r)
  set Φ : MvPolynomial.homogeneousSubmodule ι K j →ₗ[K] (τ → A) :=
    LinearMap.pi fun r : τ =>
      (evalA K (f r)).toLinearMap.comp (MvPolynomial.homogeneousSubmodule ι K j).subtype
  have hker : LinearMap.ker Φ = idealDeg I j := by
    ext ⟨h, hh⟩
    simp only [LinearMap.mem_ker, Φ, LinearMap.pi_apply, LinearMap.comp_apply,
      Submodule.coe_subtype, AlgHom.toLinearMap_apply, funext_iff, Pi.zero_apply,
      idealDeg, Submodule.mem_comap, Submodule.restrictScalars_mem, I, Ideal.mem_iInf,
      kerGradedEval, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    refine forall_congr' fun r => ?_
    rw [gradedEval_isHomogeneous (f r) hh]
    constructor
    · intro h0; rw [h0, map_zero, zero_mul]
    · intro h0
      have hc := congrArg (fun p : Polynomial A => p.coeff j) h0
      simpa [Polynomial.coeff_C_mul_X_pow] using hc
  unfold hilbertFn
  rw [← hker]
  exact (Φ.quotKerEquivRange).finrank_eq

end ApolarCalc

/-! ### Section 3: Explicit Local Artinian Gorenstein `(1, m, 1)` Algebra `GorAlg` -/

section GorAlgSection

private structure GorAlg (K : Type u) (α : Type*) where
  c0 : K
  c1 : α → K
  c2 : K

private lemma GorAlg.ext {K : Type u} {α : Type*} {x y : GorAlg K α}
    (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) : x = y := by
  cases x; cases y; simp only [GorAlg.mk.injEq]; exact ⟨h0, h1, h2⟩

variable {K : Type u} [Field K] {α : Type*} [Fintype α]

private instance : CommRing (GorAlg K α) where
  zero := ⟨0, 0, 0⟩
  one := ⟨1, 0, 0⟩
  add x y := ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩
  neg x := ⟨-x.c0, -x.c1, -x.c2⟩
  sub x y := ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2⟩
  nsmul n x := ⟨n • x.c0, n • x.c1, n • x.c2⟩
  zsmul n x := ⟨n • x.c0, n • x.c1, n • x.c2⟩
  mul x y :=
    ⟨x.c0 * y.c0,
     fun i => x.c0 * y.c1 i + y.c0 * x.c1 i,
     x.c0 * y.c2 + y.c0 * x.c2 + ∑ i : α, x.c1 i * y.c1 i⟩
  add_assoc a b c := GorAlg.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := GorAlg.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero a := GorAlg.ext (add_zero _) (add_zero _) (add_zero _)
  add_comm a b := GorAlg.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  neg_add_cancel a := GorAlg.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg a b := GorAlg.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero a := GorAlg.ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n a := GorAlg.ext (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' a := GorAlg.ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n a := GorAlg.ext
    (by change ((n + 1 : ℕ) : ℤ) • a.c0 = (n : ℤ) • a.c0 + a.c0; rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
    (funext fun i => by change ((n + 1 : ℕ) : ℤ) • a.c1 i = (n : ℤ) • a.c1 i + a.c1 i; rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
    (by change ((n + 1 : ℕ) : ℤ) • a.c2 = (n : ℤ) • a.c2 + a.c2; rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n a := GorAlg.ext
    (by change Int.negSucc n • a.c0 = -(((n + 1 : ℕ) : ℤ) • a.c0); rw [negSucc_zsmul, natCast_zsmul])
    (funext fun i => by change Int.negSucc n • a.c1 i = -(((n + 1 : ℕ) : ℤ) • a.c1 i); rw [negSucc_zsmul, natCast_zsmul])
    (by change Int.negSucc n • a.c2 = -(((n + 1 : ℕ) : ℤ) • a.c2); rw [negSucc_zsmul, natCast_zsmul])
  one_mul a := GorAlg.ext (one_mul _) (funext fun i => by show (1 : K) * a.c1 i + a.c0 * 0 = a.c1 i; ring)
    (by show (1 : K) * a.c2 + a.c0 * 0 + ∑ i : α, (0 : K) * a.c1 i = a.c2; simp)
  mul_one a := GorAlg.ext (mul_one _) (funext fun i => by show a.c0 * 0 + (1 : K) * a.c1 i = a.c1 i; ring)
    (by show a.c0 * 0 + (1 : K) * a.c2 + ∑ i : α, a.c1 i * 0 = a.c2; simp)
  mul_comm a b := GorAlg.ext (mul_comm _ _)
    (funext fun i => by show a.c0 * b.c1 i + b.c0 * a.c1 i = b.c0 * a.c1 i + a.c0 * b.c1 i; ring)
    (by
      show a.c0 * b.c2 + b.c0 * a.c2 + ∑ i : α, a.c1 i * b.c1 i =
        b.c0 * a.c2 + a.c0 * b.c2 + ∑ i : α, b.c1 i * a.c1 i
      rw [add_comm (a.c0 * b.c2), Finset.sum_congr rfl fun i _ => mul_comm (a.c1 i) (b.c1 i)])
  mul_assoc a b c := GorAlg.ext (mul_assoc _ _ _)
    (funext fun i => by
      show (a.c0 * b.c0) * c.c1 i + c.c0 * (a.c0 * b.c1 i + b.c0 * a.c1 i) =
        a.c0 * (b.c0 * c.c1 i + c.c0 * b.c1 i) + (b.c0 * c.c0) * a.c1 i
      ring)
    (by
      show (a.c0 * b.c0) * c.c2 + c.c0 * (a.c0 * b.c2 + b.c0 * a.c2 + ∑ i : α, a.c1 i * b.c1 i) +
          ∑ i : α, (a.c0 * b.c1 i + b.c0 * a.c1 i) * c.c1 i =
        a.c0 * (b.c0 * c.c2 + c.c0 * b.c2 + ∑ i : α, b.c1 i * c.c1 i) + (b.c0 * c.c0) * a.c2 +
          ∑ i : α, a.c1 i * (b.c0 * c.c1 i + c.c0 * b.c1 i)
      have h1 : ∑ i : α, (a.c0 * b.c1 i + b.c0 * a.c1 i) * c.c1 i =
          a.c0 * ∑ i : α, b.c1 i * c.c1 i + b.c0 * ∑ i : α, a.c1 i * c.c1 i := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have h2 : ∑ i : α, a.c1 i * (b.c0 * c.c1 i + c.c0 * b.c1 i) =
          b.c0 * ∑ i : α, a.c1 i * c.c1 i + c.c0 * ∑ i : α, a.c1 i * b.c1 i := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h1, h2]; ring)
  left_distrib a b c := GorAlg.ext (left_distrib _ _ _)
    (funext fun i => by
      show a.c0 * (b.c1 i + c.c1 i) + (b.c0 + c.c0) * a.c1 i =
        (a.c0 * b.c1 i + b.c0 * a.c1 i) + (a.c0 * c.c1 i + c.c0 * a.c1 i)
      ring)
    (by
      show a.c0 * (b.c2 + c.c2) + (b.c0 + c.c0) * a.c2 + ∑ i : α, a.c1 i * (b.c1 i + c.c1 i) =
        (a.c0 * b.c2 + b.c0 * a.c2 + ∑ i : α, a.c1 i * b.c1 i) +
        (a.c0 * c.c2 + c.c0 * a.c2 + ∑ i : α, a.c1 i * c.c1 i)
      have h1 : ∑ i : α, a.c1 i * (b.c1 i + c.c1 i) =
          (∑ i : α, a.c1 i * b.c1 i) + ∑ i : α, a.c1 i * c.c1 i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => left_distrib _ _ _
      rw [h1]; ring)
  right_distrib a b c := GorAlg.ext (right_distrib _ _ _)
    (funext fun i => by
      show (a.c0 + b.c0) * c.c1 i + c.c0 * (a.c1 i + b.c1 i) =
        (a.c0 * c.c1 i + c.c0 * a.c1 i) + (b.c0 * c.c1 i + c.c0 * b.c1 i)
      ring)
    (by
      show (a.c0 + b.c0) * c.c2 + c.c0 * (a.c2 + b.c2) + ∑ i : α, (a.c1 i + b.c1 i) * c.c1 i =
        (a.c0 * c.c2 + c.c0 * a.c2 + ∑ i : α, a.c1 i * c.c1 i) +
        (b.c0 * c.c2 + c.c0 * b.c2 + ∑ i : α, b.c1 i * c.c1 i)
      have h1 : ∑ i : α, (a.c1 i + b.c1 i) * c.c1 i =
          (∑ i : α, a.c1 i * c.c1 i) + ∑ i : α, b.c1 i * c.c1 i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => right_distrib _ _ _
      rw [h1]; ring)
  zero_mul a := GorAlg.ext (zero_mul _) (funext fun i => by show (0 : K) * a.c1 i + a.c0 * 0 = 0; ring)
    (by show (0 : K) * a.c2 + a.c0 * 0 + ∑ i : α, (0 : K) * a.c1 i = 0; simp)
  mul_zero a := GorAlg.ext (mul_zero _) (funext fun i => by show a.c0 * 0 + (0 : K) * a.c1 i = 0; ring)
    (by show a.c0 * 0 + (0 : K) * a.c2 + ∑ i : α, a.c1 i * 0 = 0; simp)

private instance : Algebra K (GorAlg K α) where
  algebraMap :=
    { toFun := fun k => ⟨k, 0, 0⟩
      map_one' := rfl
      map_mul' := fun x y => GorAlg.ext rfl
        (funext fun i => by show (0 : K) = x * 0 + y * 0; ring)
        (by show (0 : K) = x * 0 + y * 0 + ∑ i : α, (0 : K) * 0; simp)
      map_zero' := rfl
      map_add' := fun x y => GorAlg.ext rfl (funext fun i => by show (0 : K) = 0 + 0; ring)
        (by show (0 : K) = 0 + 0; ring) }
  smul k x := ⟨k * x.c0, fun i => k * x.c1 i, k * x.c2⟩
  commutes' _ _ := mul_comm _ _
  smul_def' k x := GorAlg.ext rfl
    (funext fun i => by show k * x.c1 i = k * x.c1 i + x.c0 * 0; ring)
    (by show k * x.c2 = k * x.c2 + x.c0 * 0 + ∑ i : α, (0 : K) * x.c1 i; simp)

private lemma GorAlg.zero_c0 : (0 : GorAlg K α).c0 = 0 := rfl
private lemma GorAlg.zero_c1 (i : α) : (0 : GorAlg K α).c1 i = 0 := rfl
private lemma GorAlg.zero_c2 : (0 : GorAlg K α).c2 = 0 := rfl
private lemma GorAlg.one_c0 : (1 : GorAlg K α).c0 = 1 := rfl
private lemma GorAlg.one_c1 (i : α) : (1 : GorAlg K α).c1 i = 0 := rfl
private lemma GorAlg.one_c2 : (1 : GorAlg K α).c2 = 0 := rfl
private lemma GorAlg.add_c0 (x y : GorAlg K α) : (x + y).c0 = x.c0 + y.c0 := rfl
private lemma GorAlg.add_c1 (x y : GorAlg K α) (i : α) : (x + y).c1 i = x.c1 i + y.c1 i := rfl
private lemma GorAlg.add_c2 (x y : GorAlg K α) : (x + y).c2 = x.c2 + y.c2 := rfl
private lemma GorAlg.sub_c0 (x y : GorAlg K α) : (x - y).c0 = x.c0 - y.c0 := rfl
private lemma GorAlg.sub_c1 (x y : GorAlg K α) (i : α) : (x - y).c1 i = x.c1 i - y.c1 i := rfl
private lemma GorAlg.sub_c2 (x y : GorAlg K α) : (x - y).c2 = x.c2 - y.c2 := rfl
private lemma GorAlg.mul_c0 (x y : GorAlg K α) : (x * y).c0 = x.c0 * y.c0 := rfl
private lemma GorAlg.mul_c1 (x y : GorAlg K α) (i : α) :
    (x * y).c1 i = x.c0 * y.c1 i + y.c0 * x.c1 i := rfl
private lemma GorAlg.mul_c2 (x y : GorAlg K α) :
    (x * y).c2 = x.c0 * y.c2 + y.c0 * x.c2 + ∑ i : α, x.c1 i * y.c1 i := rfl
private lemma GorAlg.algMap_c0 (k : K) : (algebraMap K (GorAlg K α) k).c0 = k := rfl
private lemma GorAlg.algMap_c1 (k : K) (i : α) : (algebraMap K (GorAlg K α) k).c1 i = 0 := rfl
private lemma GorAlg.algMap_c2 (k : K) : (algebraMap K (GorAlg K α) k).c2 = 0 := rfl

private lemma GorAlg.sum_c0 {τ : Type*} (s : Finset τ) (g : τ → GorAlg K α) :
    (∑ i ∈ s, g i).c0 = ∑ i ∈ s, (g i).c0 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, GorAlg.add_c0, ih]

private lemma GorAlg.sum_c1 {τ : Type*} (s : Finset τ) (g : τ → GorAlg K α) (t : α) :
    (∑ i ∈ s, g i).c1 t = ∑ i ∈ s, (g i).c1 t := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, GorAlg.add_c1, ih]

private lemma GorAlg.sum_c2 {τ : Type*} (s : Finset τ) (g : τ → GorAlg K α) :
    (∑ i ∈ s, g i).c2 = ∑ i ∈ s, (g i).c2 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, GorAlg.add_c2, ih]

private def gorAlgLinearEquiv (K : Type u) [Field K] (α : Type*) [Fintype α] :
    GorAlg K α ≃ₗ[K] K × (α → K) × K where
  toFun x := (x.c0, x.c1, x.c2)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private instance : FiniteDimensional K (GorAlg K α) :=
  (gorAlgLinearEquiv K α).symm.finiteDimensional

private lemma gorAlg_finrank (K : Type u) [Field K] (α : Type*) [Fintype α] :
    Module.finrank K (GorAlg K α) = Fintype.card α + 2 := by
  rw [(gorAlgLinearEquiv K α).finrank_eq, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_self, Module.finrank_fintype_fun_eq_card]
  omega

private lemma gorAlg_isUnit_iff (x : GorAlg K α) : IsUnit x ↔ x.c0 ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ h0
    have h1 := congrArg GorAlg.c0 u.mul_inv
    rw [GorAlg.mul_c0, GorAlg.one_c0, h0, zero_mul] at h1
    exact zero_ne_one h1
  · intro h0
    let y : GorAlg K α :=
      ⟨x.c0⁻¹, fun i => -(x.c0⁻¹ ^ 2) * x.c1 i,
       -(x.c0⁻¹ ^ 2) * x.c2 + x.c0⁻¹ ^ 3 * ∑ i : α, (x.c1 i) ^ 2⟩
    refine isUnit_iff_exists_inv.mpr ⟨y, GorAlg.ext ?_ ?_ ?_⟩
    · exact mul_inv_cancel₀ h0
    · funext i
      rw [GorAlg.mul_c1, GorAlg.one_c1]
      dsimp only [y]
      field_simp [h0]; ring
    · rw [GorAlg.mul_c2, GorAlg.one_c2]
      dsimp only [y]
      have hsum : ∑ i : α, x.c1 i * (-(x.c0⁻¹ ^ 2) * x.c1 i) =
          -(x.c0⁻¹ ^ 2) * ∑ i : α, (x.c1 i) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsum]
      field_simp [h0]
      ring

private lemma sum_single_mul_single [DecidableEq α] (i j : α) :
    (∑ t : α, (Pi.single i (1 : K) : α → K) t * (Pi.single j (1 : K) : α → K) t) =
      if i = j then 1 else 0 := by
  rw [Finset.sum_eq_single i (fun t _ hne => by simp [Pi.single_eq_of_ne hne])
    (fun habs => absurd (Finset.mem_univ i) habs)]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private instance : IsLocalRing (GorAlg K α) := by
  have : Nontrivial (GorAlg K α) := ⟨⟨1, 0, fun h => one_ne_zero (congrArg GorAlg.c0 h)⟩⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
  by_cases h0 : x.c0 = 0
  · right
    rw [gorAlg_isUnit_iff, GorAlg.sub_c0, GorAlg.one_c0, h0, sub_zero]
    exact one_ne_zero
  · left
    exact (gorAlg_isUnit_iff x).mpr h0

private lemma gorAlg_mem_maxIdeal_iff (x : GorAlg K α) :
    x ∈ IsLocalRing.maximalIdeal (GorAlg K α) ↔ x.c0 = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, gorAlg_isUnit_iff, not_not]

private lemma gorAlg_mem_maxIdeal_sq_iff [DecidableEq α] [Nonempty α] (x : GorAlg K α) :
    x ∈ IsLocalRing.maximalIdeal (GorAlg K α) ^ 2 ↔ x.c0 = 0 ∧ x.c1 = 0 := by
  constructor
  · intro hx
    rw [sq] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [gorAlg_mem_maxIdeal_iff] at ha hb
      refine ⟨by rw [GorAlg.mul_c0, ha, zero_mul], funext fun i => by rw [GorAlg.mul_c1, ha, hb]; simp⟩
    · intro a b ha hb
      exact ⟨by rw [GorAlg.add_c0, ha.1, hb.1, add_zero],
             funext fun i => by rw [GorAlg.add_c1, ha.2, hb.2]; simp⟩
  · rintro ⟨h0, h1⟩
    obtain ⟨i₀⟩ := ‹Nonempty α›
    let v : GorAlg K α := ⟨0, Pi.single i₀ (1 : K), 0⟩
    have hv : v ∈ IsLocalRing.maximalIdeal (GorAlg K α) := (gorAlg_mem_maxIdeal_iff v).mpr rfl
    have hv2 : v * v = ⟨0, 0, 1⟩ := by
      apply GorAlg.ext (by rw [GorAlg.mul_c0]; simp [v])
        (funext fun i => by rw [GorAlg.mul_c1]; simp [v])
      rw [GorAlg.mul_c2]; simp [v, sum_single_mul_single]
    have hx : x = algebraMap K (GorAlg K α) x.c2 * (v * v) := by
      rw [hv2]
      apply GorAlg.ext
      · rw [GorAlg.mul_c0, GorAlg.algMap_c0]; simp [h0]
      · funext i; rw [GorAlg.mul_c1, GorAlg.algMap_c0, GorAlg.algMap_c1]; simp [h1]
      · rw [GorAlg.mul_c2, GorAlg.algMap_c0, GorAlg.algMap_c2]; simp [GorAlg.algMap_c1]
    rw [hx, sq]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hv hv)

private lemma gorAlg_maxIdeal_cube_eq_bot [DecidableEq α] [Nonempty α] :
    IsLocalRing.maximalIdeal (GorAlg K α) ^ 3 = ⊥ := by
  rw [pow_succ, Submodule.eq_bot_iff]
  intro x hx
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro a ha b hb
    rw [gorAlg_mem_maxIdeal_sq_iff] at ha
    rw [gorAlg_mem_maxIdeal_iff] at hb
    apply GorAlg.ext
    · rw [GorAlg.mul_c0, ha.1, zero_mul, GorAlg.zero_c0]
    · funext i; rw [GorAlg.mul_c1, ha.1, hb, GorAlg.zero_c1]; ring
    · rw [GorAlg.mul_c2, ha.1, hb, ha.2, GorAlg.zero_c2]; simp
  · intro a b ha hb; simp [ha, hb]

private lemma gorAlg_socle_eq_sq [DecidableEq α] [Nonempty α] :
    (⊥ : Ideal (GorAlg K α)).colon (IsLocalRing.maximalIdeal (GorAlg K α)) ⊓
      IsLocalRing.maximalIdeal (GorAlg K α) = IsLocalRing.maximalIdeal (GorAlg K α) ^ 2 := by
  ext x
  simp only [Ideal.mem_inf, Submodule.mem_colon, Submodule.mem_bot,
    gorAlg_mem_maxIdeal_sq_iff, gorAlg_mem_maxIdeal_iff]
  constructor
  · rintro ⟨hcol, h0⟩
    refine ⟨h0, funext fun i => ?_⟩
    let v : GorAlg K α := ⟨0, Pi.single i (1 : K), 0⟩
    have hv : v ∈ IsLocalRing.maximalIdeal (GorAlg K α) := (gorAlg_mem_maxIdeal_iff v).mpr rfl
    have hxv : x * v = 0 := by simpa [smul_eq_mul] using hcol v hv
    have hc2 := congrArg GorAlg.c2 hxv
    rw [GorAlg.mul_c2, GorAlg.zero_c2] at hc2
    simp only [v, h0, zero_mul, mul_zero, add_zero, zero_add] at hc2
    rw [Finset.sum_eq_single i (fun j _ hne => by simp [Pi.single_eq_of_ne hne])
      (fun habs => absurd (Finset.mem_univ i) habs)] at hc2
    simpa using hc2
  · rintro ⟨h0, h1⟩
    refine ⟨fun b hb => ?_, h0⟩
    have hb0 : b.c0 = 0 := (gorAlg_mem_maxIdeal_iff b).mp hb
    show x * b = 0
    apply GorAlg.ext
    · rw [GorAlg.mul_c0, h0, zero_mul, GorAlg.zero_c0]
    · funext i; rw [GorAlg.mul_c1, h0, hb0, GorAlg.zero_c1]; ring
    · rw [GorAlg.mul_c2, h0, hb0, h1, GorAlg.zero_c2]; simp

private lemma gorAlg_local_gorenstein_invariants [DecidableEq α] [Nonempty α] :
    let mA := IsLocalRing.maximalIdeal (GorAlg K α)
    Module.finrank K (GorAlg K α) = Fintype.card α + 2 ∧
    Module.finrank K (((⊥ : Ideal (GorAlg K α)).colon mA ⊓ mA).restrictScalars K) = 1 ∧
    localHilbFn K (GorAlg K α) mA 0 = 1 ∧
    localHilbFn K (GorAlg K α) mA 1 = Fintype.card α ∧
    localHilbFn K (GorAlg K α) mA 2 = 1 ∧
    mA ^ 3 = ⊥ := by
  intro mA
  have hfinA : Module.finrank K (GorAlg K α) = Fintype.card α + 2 := gorAlg_finrank K α
  have hm1 : Module.finrank K (mA.restrictScalars K) = Fintype.card α + 1 := by
    let e : (mA.restrictScalars K) ≃ₗ[K] (α → K) × K :=
      { toFun := fun x => (x.1.c1, x.1.c2)
        invFun := fun p => ⟨⟨0, p.1, p.2⟩, (gorAlg_mem_maxIdeal_iff _).mpr rfl⟩
        left_inv := fun x => Subtype.ext (GorAlg.ext ((gorAlg_mem_maxIdeal_iff x.1).mp x.2).symm rfl rfl)
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [e.finrank_eq, Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_self]
  have hm2 : Module.finrank K ((mA ^ 2).restrictScalars K) = 1 := by
    let e : ((mA ^ 2).restrictScalars K) ≃ₗ[K] K :=
      { toFun := fun x => x.1.c2
        invFun := fun c => ⟨⟨0, 0, c⟩, (gorAlg_mem_maxIdeal_sq_iff _).mpr ⟨rfl, rfl⟩⟩
        left_inv := fun x => by
          have h := (gorAlg_mem_maxIdeal_sq_iff x.1).mp x.2
          exact Subtype.ext (GorAlg.ext h.1.symm h.2.symm rfl)
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [e.finrank_eq, Module.finrank_self]
  have hsoc : Module.finrank K (((⊥ : Ideal (GorAlg K α)).colon mA ⊓ mA).restrictScalars K) = 1 := by
    rw [gorAlg_socle_eq_sq]
    exact hm2
  have hm3 : mA ^ 3 = ⊥ := gorAlg_maxIdeal_cube_eq_bot
  have hhilb : ∀ t : ℕ,
      localHilbFn K (GorAlg K α) mA t + Module.finrank K ((mA ^ (t + 1)).restrictScalars K) =
        Module.finrank K ((mA ^ t).restrictScalars K) := by
    intro t
    have hle : mA ^ (t + 1) ≤ mA ^ t := Ideal.pow_le_pow_right (Nat.le_succ t)
    set N := ((mA ^ (t + 1)).restrictScalars K).comap ((mA ^ t).restrictScalars K).subtype
    have hq := Submodule.finrank_quotient_add_finrank N
    have hN : Module.finrank K N = Module.finrank K ((mA ^ (t + 1)).restrictScalars K) := by
      let eN : ((mA ^ (t + 1)).restrictScalars K) ≃ₗ[K] N :=
        { toFun := fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩
          invFun := fun x => ⟨x.1.1, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact eN.finrank_eq.symm
    rw [hN] at hq
    exact hq
  have hm0 : Module.finrank K ((mA ^ 0).restrictScalars K) = Fintype.card α + 2 := by
    have htop : ((mA ^ 0).restrictScalars K) = ⊤ := by
      ext x; simp [pow_zero, Ideal.one_eq_top]
    rw [htop, finrank_top, hfinA]
  have hm1_pow : Module.finrank K ((mA ^ 1).restrictScalars K) = Fintype.card α + 1 := by
    rw [pow_one]; exact hm1
  have hm3_dim : Module.finrank K ((mA ^ 3).restrictScalars K) = 0 := by
    have hbot : ((mA ^ 3).restrictScalars K) = ⊥ := by
      ext x; simp [hm3]
    rw [hbot, finrank_bot]
  have h0 : localHilbFn K (GorAlg K α) mA 0 + Module.finrank K ((mA ^ 1).restrictScalars K) =
      Module.finrank K ((mA ^ 0).restrictScalars K) := hhilb 0
  have h1 : localHilbFn K (GorAlg K α) mA 1 + Module.finrank K ((mA ^ 2).restrictScalars K) =
      Module.finrank K ((mA ^ 1).restrictScalars K) := hhilb 1
  have h2 : localHilbFn K (GorAlg K α) mA 2 + Module.finrank K ((mA ^ 3).restrictScalars K) =
      Module.finrank K ((mA ^ 2).restrictScalars K) := hhilb 2
  refine ⟨hfinA, hsoc, ?_, ?_, ?_, hm3⟩ <;> omega

private lemma isLocalGorenstein1m1_of_algEquiv {ι : Type v} [Fintype ι] [DecidableEq ι]
    {I : Ideal (MvPolynomial ι K)} {v : ι → K} {d_m : ℕ} (hm : 1 ≤ d_m)
    (heq : ∀ y₀ : MvPolynomial ι K, y₀ ∈ MvPolynomial.homogeneousSubmodule ι K 1 →
      MvPolynomial.eval v y₀ = 1 →
      Nonempty ((MvPolynomial ι K ⧸ (I ⊔ Ideal.span {y₀ - 1})) ≃ₐ[K] GorAlg K (Fin d_m))) :
    IsLocalGorenstein1m1 I v d_m := by
  have : Nonempty (Fin d_m) := ⟨⟨0, hm⟩⟩
  intro y₀ hy₀ heval
  obtain ⟨e⟩ := heq y₀ hy₀ heval
  set A := MvPolynomial ι K ⧸ (I ⊔ Ideal.span {y₀ - 1})
  set B := GorAlg K (Fin d_m)
  have : Nontrivial A := ⟨⟨1, 0, fun h => by
    have h1 := congrArg (fun x => (e x).c0) h
    rw [map_one, map_zero, GorAlg.one_c0, GorAlg.zero_c0] at h1
    exact one_ne_zero h1⟩⟩
  have hunit_iff : ∀ a : A, IsUnit a ↔ IsUnit (e a) := fun a =>
    ⟨fun h => h.map e.toRingHom, fun h => by
      have h' := h.map e.symm.toRingHom
      simpa using h'⟩
  let _ : IsLocalRing A := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (e a) with h | h
    · exact Or.inl ((hunit_iff a).mpr h)
    · refine Or.inr ((hunit_iff (1 - a)).mpr ?_)
      rwa [map_sub, map_one]
  refine ⟨inferInstance, ?_⟩
  set mA := IsLocalRing.maximalIdeal A
  set mB := IsLocalRing.maximalIdeal B
  have hinv := gorAlg_local_gorenstein_invariants (K := K) (α := Fin d_m)
  rw [Fintype.card_fin] at hinv
  have he_surj : Function.Surjective e.toRingHom := e.surjective
  have he_coe : ∀ a : A, e.toRingHom a = e a := fun _ => rfl
  have hmap_m : mA.map e.toRingHom = mB := by
    ext y
    rw [Ideal.mem_map_iff_of_surjective e.toRingHom he_surj]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
      rw [he_coe, ← hunit_iff x]
      exact hx
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hy ⊢
      rwa [hunit_iff, e.apply_symm_apply]
  have hmap_pow : ∀ t : ℕ, (mA ^ t).map e.toRingHom = mB ^ t := fun t => by
    rw [Ideal.map_pow, hmap_m]
  have hfin_pow : ∀ t : ℕ,
      Module.finrank K ((mA ^ t).restrictScalars K) =
        Module.finrank K ((mB ^ t).restrictScalars K) := by
    intro t
    let et : ((mA ^ t).restrictScalars K) ≃ₗ[K] ((mB ^ t).restrictScalars K) :=
      { toFun := fun x => ⟨e x.1, by
          rw [← hmap_pow t]
          exact Ideal.mem_map_of_mem e.toRingHom x.2⟩
        invFun := fun y => ⟨e.symm y.1, by
          have hy : y.1 ∈ (mA ^ t).map e.toRingHom := by rw [hmap_pow t]; exact y.2
          rw [Ideal.mem_map_iff_of_surjective e.toRingHom he_surj] at hy
          obtain ⟨x, hx, hxy⟩ := hy
          have : e.symm y.1 = x := by rw [← hxy, he_coe, e.symm_apply_apply]
          rwa [this]⟩
        left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
        map_add' := fun x y => Subtype.ext (map_add e x.1 y.1)
        map_smul' := fun r x => Subtype.ext (map_smul e r x.1) }
    exact et.finrank_eq
  have hfinA : Module.finrank K A = d_m + 2 := by
    rw [e.toLinearEquiv.finrank_eq, hinv.1]
  have hsoc : Module.finrank K (((⊥ : Ideal A).colon mA ⊓ mA).restrictScalars K) = 1 := by
    have hmap_soc : ((⊥ : Ideal A).colon mA ⊓ mA).map e.toRingHom =
        (⊥ : Ideal B).colon mB ⊓ mB := by
      ext y
      constructor
      · intro hy
        rw [Ideal.mem_map_iff_of_surjective e.toRingHom he_surj] at hy
        obtain ⟨x, ⟨hxcol, hxm⟩, rfl⟩ := hy
        refine ⟨?_, by rw [← hmap_m]; exact Ideal.mem_map_of_mem _ hxm⟩
        rw [SetLike.mem_coe, Submodule.mem_colon] at hxcol
        rw [SetLike.mem_coe, Submodule.mem_colon]
        intro b hb
        rw [SetLike.mem_coe, ← hmap_m, Ideal.mem_map_iff_of_surjective e.toRingHom he_surj] at hb
        obtain ⟨a, ha, rfl⟩ := hb
        have h0 : x * a = 0 := by
          have hbot := hxcol a ha
          rw [Submodule.mem_bot] at hbot
          simpa [smul_eq_mul] using hbot
        rw [Submodule.mem_bot]
        change e x * e a = 0
        rw [← map_mul, h0, map_zero]
      · rintro ⟨hycol, hym⟩
        rw [Ideal.mem_map_iff_of_surjective e.toRingHom he_surj]
        refine ⟨e.symm y, ⟨?_, ?_⟩, e.apply_symm_apply y⟩
        · rw [SetLike.mem_coe, Submodule.mem_colon] at hycol
          rw [SetLike.mem_coe, Submodule.mem_colon]
          intro a ha
          have hea : e a ∈ mB := by rw [← hmap_m]; exact Ideal.mem_map_of_mem _ ha
          have h0 : y * e a = 0 := by
            have hbot := hycol (e a) hea
            rw [Submodule.mem_bot] at hbot
            simpa [smul_eq_mul] using hbot
          rw [Submodule.mem_bot]
          apply e.injective
          change e (e.symm y * a) = e 0
          rw [map_mul, e.apply_symm_apply, h0, map_zero]
        · rw [SetLike.mem_coe, ← hmap_m, Ideal.mem_map_iff_of_surjective e.toRingHom he_surj] at hym
          obtain ⟨x, hx, hxy⟩ := hym
          have : e.symm y = x := by rw [← hxy, he_coe, e.symm_apply_apply]
          rwa [this]
    let es : (((⊥ : Ideal A).colon mA ⊓ mA).restrictScalars K) ≃ₗ[K]
        (((⊥ : Ideal B).colon mB ⊓ mB).restrictScalars K) :=
      { toFun := fun x => ⟨e x.1, by rw [← hmap_soc]; exact Ideal.mem_map_of_mem _ x.2⟩
        invFun := fun y => ⟨e.symm y.1, by
          have hy : y.1 ∈ ((⊥ : Ideal A).colon mA ⊓ mA).map e.toRingHom := by
            rw [hmap_soc]; exact y.2
          rw [Ideal.mem_map_iff_of_surjective e.toRingHom he_surj] at hy
          obtain ⟨x, hx, hxy⟩ := hy
          have : e.symm y.1 = x := by rw [← hxy, he_coe, e.symm_apply_apply]
          rwa [this]⟩
        left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
        map_add' := fun x y => Subtype.ext (map_add e x.1 y.1)
        map_smul' := fun r x => Subtype.ext (map_smul e r x.1) }
    rw [es.finrank_eq, hinv.2.1]
  have : FiniteDimensional K A := e.toLinearEquiv.symm.finiteDimensional
  have hhilb_eq : ∀ t : ℕ, localHilbFn K A mA t = localHilbFn K B mB t := by
    intro t
    have hA : localHilbFn K A mA t + Module.finrank K ((mA ^ (t + 1)).restrictScalars K) =
        Module.finrank K ((mA ^ t).restrictScalars K) := by
      have hle : mA ^ (t + 1) ≤ mA ^ t := Ideal.pow_le_pow_right (Nat.le_succ t)
      set N := ((mA ^ (t + 1)).restrictScalars K).comap ((mA ^ t).restrictScalars K).subtype
      have hq := Submodule.finrank_quotient_add_finrank N
      have hN : Module.finrank K N = Module.finrank K ((mA ^ (t + 1)).restrictScalars K) := by
        let eN : ((mA ^ (t + 1)).restrictScalars K) ≃ₗ[K] N :=
          { toFun := fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩
            invFun := fun x => ⟨x.1.1, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        exact eN.finrank_eq.symm
      rw [hN] at hq
      exact hq
    have hB : localHilbFn K B mB t + Module.finrank K ((mB ^ (t + 1)).restrictScalars K) =
        Module.finrank K ((mB ^ t).restrictScalars K) := by
      have hle : mB ^ (t + 1) ≤ mB ^ t := Ideal.pow_le_pow_right (Nat.le_succ t)
      set N := ((mB ^ (t + 1)).restrictScalars K).comap ((mB ^ t).restrictScalars K).subtype
      have hq := Submodule.finrank_quotient_add_finrank N
      have hN : Module.finrank K N = Module.finrank K ((mB ^ (t + 1)).restrictScalars K) := by
        let eN : ((mB ^ (t + 1)).restrictScalars K) ≃ₗ[K] N :=
          { toFun := fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩
            invFun := fun x => ⟨x.1.1, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        exact eN.finrank_eq.symm
      rw [hN] at hq
      exact hq
    rw [hfin_pow t, hfin_pow (t + 1)] at hA
    omega
  have hm3 : mA ^ 3 = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hex : e x ∈ mB ^ 3 := by rw [← hmap_pow 3]; exact Ideal.mem_map_of_mem _ hx
    rw [hinv.2.2.2.2.2, Submodule.mem_bot] at hex
    exact e.injective (by rwa [map_zero])
  exact ⟨hfinA, hsoc, by rw [hhilb_eq]; exact hinv.2.2.1,
    by rw [hhilb_eq]; exact hinv.2.2.2.1, by rw [hhilb_eq]; exact hinv.2.2.2.2.1, hm3⟩

end GorAlgSection

/-! ### Section 4: Projective Line `ℙ¹` Vandermonde Helpers -/

section ProjLineVandermonde

variable {K : Type u} [Field K]

private lemma exists_nonvanishing_shift [CharZero K] {k : ℕ} (L : Fin k → Fin 2 → K)
    (hL : PairwiseNonProp L) :
    ∃ lam : K, ∀ r : Fin k, L r 0 + lam * L r 1 ≠ 0 := by
  classical
  let P : Polynomial K := ∏ r : Fin k, (Polynomial.C (L r 0) + Polynomial.C (L r 1) * Polynomial.X)
  have hPne : P ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro r _ h0
    have h00 := congrArg (fun p : Polynomial K => p.coeff 0) h0
    have h01 := congrArg (fun p : Polynomial K => p.coeff 1) h0
    simp at h00 h01
    apply hL.1 r
    funext i
    fin_cases i <;> assumption
  obtain ⟨lam, hlam⟩ := Infinite.exists_notMem_finset P.roots.toFinset
  refine ⟨lam, fun r hr => hlam ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def,
      Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ r)
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
      Polynomial.eval_X, mul_comm]
  exact hr

private lemma ratios_injective {k : ℕ} (L : Fin k → Fin 2 → K) (hL : PairwiseNonProp L)
    {lam : K} (hu : ∀ r : Fin k, L r 0 + lam * L r 1 ≠ 0) :
    Function.Injective fun r : Fin k => L r 1 / (L r 0 + lam * L r 1) := by
  intro r s hrs
  by_contra hne
  have hcr : L r 1 * (L s 0 + lam * L s 1) = L s 1 * (L r 0 + lam * L r 1) := by
    rwa [div_eq_div_iff (hu r) (hu s)] at hrs
  have hdet : L r 1 * L s 0 = L s 1 * L r 0 := by
    linear_combination hcr
  by_cases hs0 : L s 0 = 0
  · have hs1 : L s 1 ≠ 0 := by
      intro h0
      apply hL.1 s
      funext i; fin_cases i <;> assumption
    have hr0 : L r 0 = 0 := by
      rw [hs0, mul_zero] at hdet
      exact (mul_eq_zero.mp hdet.symm).resolve_left hs1
    apply hL.2 r s hne (L r 1 / L s 1)
    funext i; fin_cases i
    · simp [hr0, hs0]
    · simp [div_mul_cancel₀ _ hs1]
  · apply hL.2 r s hne (L r 0 / L s 0)
    funext i; fin_cases i
    · simp [div_mul_cancel₀ _ hs0]
    · simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hs0]
      exact hdet.trans (mul_comm _ _)

private lemma evalP_finrank_eq [CharZero K] {k m : ℕ} (L : Fin k → Fin 2 → K)
    (hL : PairwiseNonProp L) (j : ℕ) :
    let ev : MvPolynomial.homogeneousSubmodule (VarIdx k m) K j →ₗ[K] (Fin k → K) :=
      { toFun := fun h r => MvPolynomial.eval (pointVec (L r)) h.1
        map_add' := fun x y => funext fun r => map_add _ _ _
        map_smul' := fun c x => funext fun r => by simp }
    Module.finrank K (LinearMap.range ev) = min k (j + 1) := by
  classical
  intro ev
  set t := min k (j + 1)
  have hle_k : Module.finrank K (LinearMap.range ev) ≤ k := by
    calc Module.finrank K (LinearMap.range ev)
        ≤ Module.finrank K (Fin k → K) := Submodule.finrank_le _
      _ = k := Module.finrank_fin_fun K
  have hle_j : Module.finrank K (LinearMap.range ev) ≤ j + 1 := by
    let gens : Fin (j + 1) → (Fin k → K) := fun a r => (L r 0) ^ (j - a.val) * (L r 1) ^ a.val
    have hrange_le : LinearMap.range ev ≤ Submodule.span K (Set.range gens) := by
      rintro _ ⟨⟨h, hh⟩, rfl⟩
      have heq : ev ⟨h, hh⟩ = ∑ α ∈ h.support, h.coeff α •
          (fun r : Fin k => MvPolynomial.eval (pointVec (L r)) (MvPolynomial.monomial α (1 : K))) := by
        ext r
        simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        conv_lhs => rw [h.as_sum, map_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, one_mul]
      rw [heq]
      refine Submodule.sum_mem _ fun α hα => Submodule.smul_mem _ _ ?_
      by_cases hU : ∃ p : Fin k × Fin m, α (Sum.inr p) ≠ 0
      · obtain ⟨p, hp⟩ := hU
        have hzero : (fun r : Fin k => MvPolynomial.eval (pointVec (L r))
            (MvPolynomial.monomial α (1 : K))) = 0 := by
          funext r
          rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod]
          apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hp)
          simp [pointVec, zero_pow hp]
        rw [hzero]
        exact Submodule.zero_mem _
      · push Not at hU
        have hdeg : α (Sum.inl 0) + α (Sum.inl 1) = j := by
          have hs : Finsupp.weight (1 : VarIdx k m → ℕ) α = j := hh (MvPolynomial.mem_support_iff.mp hα)
          rw [weight1_eq_fintype_sum, Fintype.sum_sum_type, Fin.sum_univ_two] at hs
          have h0 : ∑ p : Fin k × Fin m, α (Sum.inr p) = 0 :=
            Finset.sum_eq_zero fun p _ => hU p
          omega
        have ha_lt : α (Sum.inl 1) < j + 1 := by omega
        have heq_g : (fun r : Fin k => MvPolynomial.eval (pointVec (L r))
            (MvPolynomial.monomial α (1 : K))) = gens ⟨α (Sum.inl 1), ha_lt⟩ := by
          funext r
          rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fintype.prod_sum_type, Fin.prod_univ_two]
          have hp1 : ∏ p : Fin k × Fin m, pointVec (L r) (Sum.inr p) ^ α (Sum.inr p) = 1 :=
            Finset.prod_eq_one fun p _ => by simp [hU p]
          rw [hp1, mul_one]
          have hsub : j - α (Sum.inl 1) = α (Sum.inl 0) := by omega
          simp [gens, pointVec, hsub]
        rw [heq_g]
        exact Submodule.subset_span ⟨⟨α (Sum.inl 1), ha_lt⟩, rfl⟩
    calc Module.finrank K (LinearMap.range ev)
        ≤ Module.finrank K (Submodule.span K (Set.range gens)) := Submodule.finrank_mono hrange_le
      _ = Module.finrank K (LinearMap.range (Fintype.linearCombination K gens)) := by
          rw [Fintype.range_linearCombination]
      _ ≤ Module.finrank K (Fin (j + 1) → K) := LinearMap.finrank_range_le _
      _ = j + 1 := Module.finrank_fin_fun K
  have hge : t ≤ Module.finrank K (LinearMap.range ev) := by
    obtain ⟨lam, hu⟩ := exists_nonvanishing_shift L hL
    have hinj := ratios_injective L hL hu
    let M0 : MvPolynomial (VarIdx k m) K :=
      MvPolynomial.X (Sum.inl 0) + MvPolynomial.C lam * MvPolynomial.X (Sum.inl 1)
    let M1 : MvPolynomial (VarIdx k m) K := MvPolynomial.X (Sum.inl 1)
    have hM0_hom : M0.IsHomogeneous 1 := by
      have h1 : (MvPolynomial.C lam * MvPolynomial.X (Sum.inl 1 : VarIdx k m)).IsHomogeneous 1 := by
        simpa using (MvPolynomial.isHomogeneous_C (VarIdx k m) lam).mul
          (MvPolynomial.isHomogeneous_X K (Sum.inl 1 : VarIdx k m))
      exact (MvPolynomial.isHomogeneous_X K (Sum.inl 0)).add h1
    have hM1_hom : M1.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X K (Sum.inl 1)
    let ψ : (Fin t → K) →ₗ[K] LinearMap.range ev :=
      { toFun := fun c =>
          let h : MvPolynomial (VarIdx k m) K := ∑ a : Fin t, MvPolynomial.C (c a) * M0 ^ (j - a.val) * M1 ^ a.val
          have hh : h ∈ MvPolynomial.homogeneousSubmodule (VarIdx k m) K j := by
            apply MvPolynomial.IsHomogeneous.sum
            intro a _
            have h1 := (MvPolynomial.isHomogeneous_C (VarIdx k m) (c a)).mul (hM0_hom.pow (j - a.val))
            have h2 := h1.mul (hM1_hom.pow a.val)
            have ha_le : a.val ≤ j := by have := a.isLt; omega
            have : 0 + 1 * (j - a.val) + 1 * a.val = j := by omega
            rwa [this] at h2
          ⟨ev ⟨h, hh⟩, ⟨⟨h, hh⟩, rfl⟩⟩
        map_add' := fun c₁ c₂ => Subtype.ext <| funext fun r => by
          simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add, Pi.add_apply,
            map_sum, map_mul, map_add, MvPolynomial.eval_C, add_mul, Finset.sum_add_distrib]
        map_smul' := fun s c => Subtype.ext <| funext fun r => by
          simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, SetLike.val_smul,
            Pi.smul_apply, smul_eq_mul, map_sum, map_mul, MvPolynomial.eval_C, Finset.mul_sum,
            mul_assoc] }
    have hψ_inj : Function.Injective ψ := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      let p : Polynomial K := ∑ a : Fin t, Polynomial.C (c a) * Polynomial.X ^ a.val
      have hp_deg : p.natDegree < t ∨ p = 0 := by
        by_cases hp0 : p = 0
        · exact Or.inr hp0
        · left
          refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
          have htpos : 0 < t := Nat.pos_of_ne_zero fun ht0 => by
            apply hp0
            have : IsEmpty (Fin t) := by rw [ht0]; infer_instance
            simp [p]
          change Finset.univ.sup (fun a : Fin t => (Polynomial.C (c a) * Polynomial.X ^ a.val).natDegree) < t
          rw [Finset.sup_lt_iff htpos]
          intro a _
          exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt a.isLt
      have hroots : ∀ r : Fin t, p.eval (L (Fin.castLE (min_le_left k (j + 1)) r) 1 /
          (L (Fin.castLE (min_le_left k (j + 1)) r) 0 +
            lam * L (Fin.castLE (min_le_left k (j + 1)) r) 1)) = 0 := by
        intro r
        set r' : Fin k := Fin.castLE (min_le_left k (j + 1)) r
        have hval := congrArg (fun x => x.1 r') hc
        have hval' : (∑ a : Fin t, MvPolynomial.eval (pointVec (L r'))
          (MvPolynomial.C (c a) * M0 ^ (j - a.val) * M1 ^ a.val)) = 0 := by
          simpa [ψ, ev] using hval
        have hevM0 : MvPolynomial.eval (pointVec (L r')) M0 = L r' 0 + lam * L r' 1 := by
          simp [M0, pointVec]
        have hevM1 : MvPolynomial.eval (pointVec (L r')) M1 = L r' 1 := by
          simp [M1, pointVec]
        simp only [map_mul, map_pow, MvPolynomial.eval_C, hevM0, hevM1] at hval'
        have hfact : (L r' 0 + lam * L r' 1) ^ j *
            p.eval (L r' 1 / (L r' 0 + lam * L r' 1)) = 0 := by
          rw [Polynomial.eval_finsetSum, Finset.mul_sum, ← hval']
          refine Finset.sum_congr rfl fun a _ => ?_
          have ha_le : a.val ≤ j := by have := a.isLt; omega
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
            div_pow]
          have hu' := hu r'
          have hpow : (L r' 0 + lam * L r' 1) ^ j =
              (L r' 0 + lam * L r' 1) ^ (j - a.val) * (L r' 0 + lam * L r' 1) ^ a.val := by
            rw [← pow_add, Nat.sub_add_cancel ha_le]
          rw [hpow]
          field_simp [hu']
        exact (mul_eq_zero.mp hfact).resolve_left (pow_ne_zero j (hu r'))
      have hp0 : p = 0 := by
        rcases hp_deg with hlt | h0
        · by_contra hpne
          let pts : Finset K := Finset.univ.image fun r : Fin t =>
            L (Fin.castLE (min_le_left k (j + 1)) r) 1 /
              (L (Fin.castLE (min_le_left k (j + 1)) r) 0 +
                lam * L (Fin.castLE (min_le_left k (j + 1)) r) 1)
          have hcard : pts.card = t := by
            rw [Finset.card_image_of_injective]
            · exact Fintype.card_fin t
            · intro r₁ r₂ heq
              exact Fin.castLE_injective _ (hinj heq)
          have hsub : pts ⊆ p.roots.toFinset := by
            intro x hx
            rw [Finset.mem_image] at hx
            obtain ⟨r, _, rfl⟩ := hx
            rw [Multiset.mem_toFinset, Polynomial.mem_roots hpne, Polynomial.IsRoot.def]
            exact hroots r
          have hle := Finset.card_le_card hsub
          have hle2 := (Multiset.toFinset_card_le p.roots).trans (Polynomial.card_roots' p)
          omega
        · exact h0
      funext a
      have hc0 := congrArg (fun q : Polynomial K => q.coeff a.val) hp0
      rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hc0
      rw [Finset.sum_eq_single a (fun b _ hne => by
            rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm (Fin.val_ne_of_ne hne))])
          (fun habs => absurd (Finset.mem_univ a) habs)] at hc0
      simpa [Polynomial.coeff_C_mul_X_pow] using hc0
    calc t = Module.finrank K (Fin t → K) := (Module.finrank_fin_fun K).symm
      _ ≤ Module.finrank K (LinearMap.range ev) := LinearMap.finrank_le_finrank_of_injective hψ_inj
  omega

end ProjLineVandermonde

/-! ### Section 5: Lemma 2.1 (`naturalIdealZ`) and Theorem 1.1(5) Moduli Family -/

section NaturalZAndModuli

variable {K : Type u} [Field K]

private noncomputable def pickNzCoord {L : Fin 2 → K} (hL : L ≠ 0) : {a : Fin 2 // L a ≠ 0} := by
  classical
  exact if h0 : L 0 ≠ 0 then ⟨0, h0⟩
  else ⟨1, fun h1 => hL (funext fun i => by fin_cases i <;> simp_all)⟩

private noncomputable def dualNr {k m : ℕ} {L : Fin 2 → K} (hL : L ≠ 0) :
    MvPolynomial (VarIdx k m) K :=
  let a := pickNzCoord hL
  MvPolynomial.C (L a.1)⁻¹ * MvPolynomial.X (Sum.inl a.1)

private lemma dualNr_isHomogeneous {k m : ℕ} {L : Fin 2 → K} (hL : L ≠ 0) :
    (dualNr (k := k) (m := m) hL).IsHomogeneous 1 := by
  have h := (MvPolynomial.isHomogeneous_C (VarIdx k m) (L (pickNzCoord hL).1)⁻¹).mul
    (MvPolynomial.isHomogeneous_X K (Sum.inl (pickNzCoord hL).1 : VarIdx k m))
  simpa [dualNr] using h

private def fNaturalZr {k m : ℕ} (L : Fin 2 → K) (r : Fin k) :
    VarIdx k m → GorAlg K (Fin m)
  | Sum.inl i => ⟨L i, 0, 0⟩
  | Sum.inr (s, j) => if s = r then ⟨0, Pi.single j (1 : K), 0⟩ else 0

private lemma evalA_fNaturalZr_dualNr {k m : ℕ} {L : Fin 2 → K} (hL : L ≠ 0) (r : Fin k) :
    evalA K (fNaturalZr (m := m) L r) (dualNr hL) = 1 := by
  simp only [dualNr, evalA, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, fNaturalZr]
  apply GorAlg.ext
  · rw [GorAlg.mul_c0, GorAlg.algMap_c0, GorAlg.one_c0]
    exact inv_mul_cancel₀ (pickNzCoord hL).2
  · funext i; rw [GorAlg.mul_c1, GorAlg.algMap_c0, GorAlg.algMap_c1, GorAlg.one_c1]; simp
  · rw [GorAlg.mul_c2, GorAlg.algMap_c0, GorAlg.algMap_c2, GorAlg.one_c2]; simp [GorAlg.algMap_c1]

private lemma X_inl_sub_dualNr_mem {k m : ℕ} {L : Fin 2 → K} (hL : L ≠ 0)
    {I : Ideal (MvPolynomial (VarIdx k m) K)} (hmu : dualMu (k := k) (m := m) L ∈ I)
    (b : Fin 2) :
    MvPolynomial.X (Sum.inl b) - MvPolynomial.C (L b) * dualNr (k := k) (m := m) hL ∈ I := by
  have hN : dualNr (k := k) (m := m) hL =
      MvPolynomial.C (L (pickNzCoord hL).1)⁻¹ * MvPolynomial.X (Sum.inl (pickNzCoord hL).1) := rfl
  rw [hN]
  have hL01 : ∀ (a : Fin 2), L a ≠ 0 →
      MvPolynomial.X (Sum.inl b) -
        MvPolynomial.C (L b) * (MvPolynomial.C (L a)⁻¹ * MvPolynomial.X (Sum.inl a)) ∈ I := by
    intro a ha
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x =>
      match x with
      | ⟨0, _⟩ => Or.inl rfl
      | ⟨1, _⟩ => Or.inr rfl
    rcases hfin2 a with rfl | rfl <;> rcases hfin2 b with rfl | rfl
    · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul, sub_self]
      exact I.zero_mem
    · have h1 : MvPolynomial.C (L 0)⁻¹ * MvPolynomial.C (L 0) = (1 : MvPolynomial (VarIdx k m) K) := by
        rw [← map_mul, inv_mul_cancel₀ ha, map_one]
      have heq : MvPolynomial.X (Sum.inl 1) -
            MvPolynomial.C (L 1) * (MvPolynomial.C (L 0)⁻¹ * MvPolynomial.X (Sum.inl 0)) =
          MvPolynomial.C (-(L 0)⁻¹) * dualMu (k := k) (m := m) L := by
        unfold dualMu
        rw [map_neg, neg_mul, mul_sub, neg_sub, ← mul_assoc, ← mul_assoc, h1, one_mul,
            ← mul_assoc, mul_comm (MvPolynomial.C (L 1)) (MvPolynomial.C (L 0)⁻¹)]
      rw [heq]
      exact I.mul_mem_left _ hmu
    · have h1 : MvPolynomial.C (L 1)⁻¹ * MvPolynomial.C (L 1) = (1 : MvPolynomial (VarIdx k m) K) := by
        rw [← map_mul, inv_mul_cancel₀ ha, map_one]
      have heq : MvPolynomial.X (Sum.inl 0) -
            MvPolynomial.C (L 0) * (MvPolynomial.C (L 1)⁻¹ * MvPolynomial.X (Sum.inl 1)) =
          MvPolynomial.C (L 1)⁻¹ * dualMu (k := k) (m := m) L := by
        unfold dualMu
        rw [mul_sub, ← mul_assoc, ← mul_assoc, h1, one_mul,
            ← mul_assoc, mul_comm (MvPolynomial.C (L 0)) (MvPolynomial.C (L 1)⁻¹)]
      rw [heq]
      exact I.mul_mem_left _ hmu
    · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul, sub_self]
      exact I.zero_mem
  exact hL01 (pickNzCoord hL).1 (pickNzCoord hL).2

private lemma naturalIdealZr_eq_kerGradedEval {k m : ℕ} (hm : 1 ≤ m)
    {L : Fin 2 → K} (hL : L ≠ 0) (r : Fin k) :
    naturalIdealZr (m := m) L r = kerGradedEval K (fNaturalZr (m := m) L r) := by
  set I := naturalIdealZr (m := m) L r
  set J := kerGradedEval K (fNaturalZr (m := m) L r)
  have hle : I ≤ J := by
    dsimp only [I]
    unfold naturalIdealZr
    rw [Ideal.span_le]
    intro f hf
    rw [SetLike.mem_coe]
    dsimp only [J, kerGradedEval]
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rcases hf with ((((rfl | ⟨s, j, hne, rfl⟩) | ⟨i, j, hne, rfl⟩) | ⟨i, j, rfl⟩) | ⟨i, rfl⟩)
    · simp only [dualMu, gradedEval, map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        fNaturalZr]
      have h0 : algebraMap K (Polynomial (GorAlg K (Fin m))) (L 1) * (Polynomial.C ⟨L 0, 0, 0⟩ * Polynomial.X) =
          algebraMap K (Polynomial (GorAlg K (Fin m))) (L 0) * (Polynomial.C ⟨L 1, 0, 0⟩ * Polynomial.X) := by
        change Polynomial.C (⟨L 1, 0, 0⟩ : GorAlg K (Fin m)) * (Polynomial.C (⟨L 0, 0, 0⟩ : GorAlg K (Fin m)) * Polynomial.X) =
          Polynomial.C (⟨L 0, 0, 0⟩ : GorAlg K (Fin m)) * (Polynomial.C (⟨L 1, 0, 0⟩ : GorAlg K (Fin m)) * Polynomial.X)
        rw [← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul]
        congr 2
        exact GorAlg.ext (mul_comm _ _) (funext fun i => by rw [GorAlg.mul_c1, GorAlg.mul_c1]; simp)
          (by rw [GorAlg.mul_c2, GorAlg.mul_c2]; simp)
      rw [h0, sub_self]
    · simp [gradedEval, fNaturalZr, hne]
    · simp only [gradedEval, map_mul, MvPolynomial.aeval_X, fNaturalZr, ↓reduceIte]
      have hmul : (⟨0, Pi.single i (1 : K), 0⟩ : GorAlg K (Fin m)) * ⟨0, Pi.single j (1 : K), 0⟩ = 0 := by
        apply GorAlg.ext (by rw [GorAlg.mul_c0, GorAlg.zero_c0]; ring)
          (funext fun l => by rw [GorAlg.mul_c1, GorAlg.zero_c1]; simp)
        rw [GorAlg.mul_c2, GorAlg.zero_c2]; simp [sum_single_mul_single, hne]
      calc (Polynomial.C ⟨0, Pi.single i (1 : K), 0⟩ * Polynomial.X) *
            (Polynomial.C ⟨0, Pi.single j (1 : K), 0⟩ * Polynomial.X)
          = Polynomial.C ((⟨0, Pi.single i (1 : K), 0⟩ : GorAlg K (Fin m)) * ⟨0, Pi.single j (1 : K), 0⟩) * Polynomial.X ^ 2 := by
            rw [Polynomial.C_mul]; ring
        _ = 0 := by rw [hmul, map_zero, zero_mul]
    · simp only [gradedEval, map_sub, map_pow, MvPolynomial.aeval_X, fNaturalZr, ↓reduceIte]
      have hsq : ∀ l : Fin m,
          (⟨0, Pi.single l (1 : K), 0⟩ : GorAlg K (Fin m)) ^ 2 = ⟨0, 0, 1⟩ := fun l => by
        rw [sq]
        apply GorAlg.ext (by rw [GorAlg.mul_c0]; ring)
          (funext fun t => by rw [GorAlg.mul_c1]; simp)
        rw [GorAlg.mul_c2]; simp [sum_single_mul_single]
      rw [mul_pow, mul_pow, ← map_pow, ← map_pow, hsq i, hsq j, sub_self]
    · simp only [gradedEval, map_pow, MvPolynomial.aeval_X, fNaturalZr, ↓reduceIte]
      have hcube : (⟨0, Pi.single i (1 : K), 0⟩ : GorAlg K (Fin m)) ^ 3 = 0 := by
        rw [pow_succ, sq]
        have hsq : (⟨0, Pi.single i (1 : K), 0⟩ : GorAlg K (Fin m)) * ⟨0, Pi.single i (1 : K), 0⟩ = ⟨0, 0, 1⟩ := by
          apply GorAlg.ext (by rw [GorAlg.mul_c0]; ring)
            (funext fun t => by rw [GorAlg.mul_c1]; simp)
          rw [GorAlg.mul_c2]; simp [sum_single_mul_single]
        rw [hsq]
        apply GorAlg.ext (by rw [GorAlg.mul_c0, GorAlg.zero_c0]; ring)
          (funext fun t => by rw [GorAlg.mul_c1, GorAlg.zero_c1]; simp)
          (by rw [GorAlg.mul_c2, GorAlg.zero_c2]; simp)
      rw [mul_pow, ← map_pow, hcube, map_zero, zero_mul]
  apply le_antisymm hle
  let i₀ : Fin m := ⟨0, hm⟩
  let N := dualNr (k := k) (m := m) hL
  have hmu : dualMu (k := k) (m := m) L ∈ I :=
    Ideal.subset_span (Or.inl (Or.inl (Or.inl (Or.inl rfl))))
  have hX_inl : ∀ b : Fin 2, MvPolynomial.X (Sum.inl b) - MvPolynomial.C (L b) * N ∈ I :=
    X_inl_sub_dualNr_mem hL hmu
  have hred : ∀ (j : ℕ) (h : MvPolynomial (VarIdx k m) K), h.IsHomogeneous j →
      ∃ (c0 : K) (c1 : Fin m → K) (c2 : K),
        h - (MvPolynomial.C c0 * N ^ j +
             (if 1 ≤ j then ∑ i : Fin m, MvPolynomial.C (c1 i) * N ^ (j - 1) * MvPolynomial.X (Sum.inr (r, i)) else 0) +
             (if 2 ≤ j then MvPolynomial.C c2 * N ^ (j - 2) * MvPolynomial.X (Sum.inr (r, i₀)) ^ 2 else 0)) ∈ I := by
    intro j h hh
    have hmon : ∀ (α : VarIdx k m →₀ ℕ) (c : K), Finsupp.weight (1 : VarIdx k m → ℕ) α = j →
        ∃ (c0 : K) (c1 : Fin m → K) (c2 : K),
          MvPolynomial.monomial α c -
            (MvPolynomial.C c0 * N ^ j +
             (if 1 ≤ j then ∑ i : Fin m, MvPolynomial.C (c1 i) * N ^ (j - 1) * MvPolynomial.X (Sum.inr (r, i)) else 0) +
             (if 2 ≤ j then MvPolynomial.C c2 * N ^ (j - 2) * MvPolynomial.X (Sum.inr (r, i₀)) ^ 2 else 0)) ∈ I := by
      intro α c hdeg
      let q := Ideal.Quotient.mk I
      have hq_inl : ∀ b : Fin 2, q (MvPolynomial.X (Sum.inl b)) = q (MvPolynomial.C (L b) * N) := by
        intro b
        rw [← sub_eq_zero, ← map_sub]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (hX_inl b)
      have hq_other : ∀ (s : Fin k) (i : Fin m), s ≠ r → q (MvPolynomial.X (Sum.inr (s, i))) = 0 := by
        intro s i hne
        exact Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.subset_span (Or.inl (Or.inl (Or.inl (Or.inr ⟨s, i, hne, rfl⟩)))))
      have hq_mul_ne : ∀ (i₁ i₂ : Fin m), i₁ ≠ i₂ →
          q (MvPolynomial.X (Sum.inr (r, i₁)) * MvPolynomial.X (Sum.inr (r, i₂))) = 0 := by
        intro i₁ i₂ hne
        exact Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨i₁, i₂, hne, rfl⟩))))
      have hq_sq : ∀ i : Fin m,
          q (MvPolynomial.X (Sum.inr (r, i)) ^ 2) = q (MvPolynomial.X (Sum.inr (r, i₀)) ^ 2) := by
        intro i
        rw [← sub_eq_zero, ← map_sub]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.subset_span (Or.inl (Or.inr ⟨i, i₀, rfl⟩)))
      have hq_cube : ∀ i : Fin m, q (MvPolynomial.X (Sum.inr (r, i)) ^ 3) = 0 := by
        intro i
        exact Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.subset_span (Or.inr ⟨i, rfl⟩))
      have hmon_eq : MvPolynomial.monomial α c =
          MvPolynomial.C c *
            (MvPolynomial.X (Sum.inl 0) ^ α (Sum.inl 0) * MvPolynomial.X (Sum.inl 1) ^ α (Sum.inl 1)) *
            (∏ p : Fin k × Fin m, MvPolynomial.X (Sum.inr p) ^ α (Sum.inr p)) := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            Fintype.prod_sum_type, Fin.prod_univ_two]
        ring
      have hdeg_split : α (Sum.inl 0) + α (Sum.inl 1) + ∑ p : Fin k × Fin m, α (Sum.inr p) = j := by
        rw [weight1_eq_fintype_sum, Fintype.sum_sum_type, Fin.sum_univ_two] at hdeg
        exact hdeg
      by_cases hother : ∃ (s : Fin k) (i : Fin m), s ≠ r ∧ α (Sum.inr (s, i)) ≠ 0
      · obtain ⟨s, i, hne, hαne⟩ := hother
        refine ⟨0, 0, 0, ?_⟩
        simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, ite_self, add_zero, sub_zero]
        rw [← Ideal.Quotient.eq_zero_iff_mem, hmon_eq, map_mul, map_mul, map_prod]
        have h0 : ∏ p : Fin k × Fin m, q (MvPolynomial.X (Sum.inr p) ^ α (Sum.inr p)) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ (s, i))
          rw [map_pow, hq_other s i hne, zero_pow hαne]
        rw [h0, mul_zero]
      · push Not at hother
        set dU := ∑ i : Fin m, α (Sum.inr (r, i))
        have hdU_eq : ∑ p : Fin k × Fin m, α (Sum.inr p) = dU := by
          rw [Fintype.sum_prod_type]
          exact Finset.sum_eq_single r
            (fun s _ hne => Finset.sum_eq_zero fun i _ => hother s i hne)
            (fun habs => absurd (Finset.mem_univ r) habs)
        have hP_deg : α (Sum.inl 0) + α (Sum.inl 1) = j - dU := by omega
        have hP_q : q (MvPolynomial.X (Sum.inl 0) ^ α (Sum.inl 0) *
            MvPolynomial.X (Sum.inl 1) ^ α (Sum.inl 1)) =
            q (MvPolynomial.C (L 0 ^ α (Sum.inl 0) * L 1 ^ α (Sum.inl 1)) * N ^ (j - dU)) := by
          rw [map_mul, map_pow, map_pow, hq_inl 0, hq_inl 1, ← map_pow, ← map_pow, ← map_mul]
          congr 1
          rw [mul_pow, mul_pow, ← map_pow, ← map_pow, ← hP_deg, pow_add, map_mul]
          ring
        have hU_prod : q (∏ p : Fin k × Fin m, MvPolynomial.X (Sum.inr p) ^ α (Sum.inr p)) =
            ∏ i : Fin m, q (MvPolynomial.X (Sum.inr (r, i)) ^ α (Sum.inr (r, i))) := by
          rw [map_prod, Fintype.prod_prod_type]
          exact Finset.prod_eq_single r
            (fun s _ hne => Finset.prod_eq_one fun i _ => by rw [hother s i hne, pow_zero, map_one])
            (fun habs => absurd (Finset.mem_univ r) habs)
        by_cases hdU0 : dU = 0
        · have hall0 : ∀ i : Fin m, α (Sum.inr (r, i)) = 0 := fun i =>
            Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun i => α (Sum.inr (r, i)))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq hdU0)
          refine ⟨c * L 0 ^ α (Sum.inl 0) * L 1 ^ α (Sum.inl 1), 0, 0, ?_⟩
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, hmon_eq, map_mul, map_mul,
              hP_q, hU_prod]
          have h1 : ∏ i : Fin m, q (MvPolynomial.X (Sum.inr (r, i)) ^ α (Sum.inr (r, i))) = 1 :=
            Finset.prod_eq_one fun i _ => by rw [hall0 i, pow_zero, map_one]
          rw [h1, mul_one, ← map_mul, hdU0, Nat.sub_zero]
          simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, ite_self, add_zero]
          congr 1; simp only [map_mul]; ring
        · by_cases hdU1 : dU = 1
          · have hex : ∃ i : Fin m, α (Sum.inr (r, i)) = 1 ∧ ∀ i' ≠ i, α (Sum.inr (r, i')) = 0 := by
              have hne : ∃ i : Fin m, α (Sum.inr (r, i)) ≠ 0 := by
                by_contra hall; push Not at hall
                have : dU = 0 := Finset.sum_eq_zero fun i _ => hall i
                omega
              obtain ⟨i, hi⟩ := hne
              have hle1 : α (Sum.inr (r, i)) ≤ 1 :=
                (Finset.single_le_sum (f := fun t => α (Sum.inr (r, t)))
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq hdU1
              have hi1 : α (Sum.inr (r, i)) = 1 := by omega
              refine ⟨i, hi1, fun i' hne' => ?_⟩
              have h2 := Finset.add_sum_erase Finset.univ (fun t => α (Sum.inr (r, t))) (Finset.mem_univ i)
              have hrest : ∑ t ∈ Finset.univ.erase i, α (Sum.inr (r, t)) = 0 := by omega
              exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun t => α (Sum.inr (r, t)))
                (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hne', Finset.mem_univ i'⟩)).trans_eq hrest)
            obtain ⟨i, hi1, hrest⟩ := hex
            have hj1 : 1 ≤ j := by omega
            refine ⟨0, Pi.single i (c * L 0 ^ α (Sum.inl 0) * L 1 ^ α (Sum.inl 1)), 0, ?_⟩
            rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, hmon_eq, map_mul, map_mul,
                hP_q, hU_prod]
            rw [Finset.prod_eq_single i (fun i' _ hne' => by rw [hrest i' hne', pow_zero, map_one])
              (fun habs => absurd (Finset.mem_univ i) habs), hi1, pow_one, ← map_mul, ← map_mul]
            simp only [map_zero, zero_mul, zero_add, hj1, ↓reduceIte, ite_self, add_zero]
            rw [Finset.sum_eq_single i (fun i' _ hne' => by simp [Pi.single_eq_of_ne hne'])
              (fun habs => absurd (Finset.mem_univ i) habs)]
            simp only [Pi.single_eq_same, hdU1]
            congr 1; simp only [map_mul]; ring
          · by_cases hdU2 : dU = 2
            · by_cases hsame : ∃ i : Fin m, α (Sum.inr (r, i)) = 2
              · obtain ⟨i, hi2⟩ := hsame
                have hrest : ∀ i' ≠ i, α (Sum.inr (r, i')) = 0 := by
                  intro i' hne'
                  have h2 := Finset.add_sum_erase Finset.univ (fun t => α (Sum.inr (r, t))) (Finset.mem_univ i)
                  have hz : ∑ t ∈ Finset.univ.erase i, α (Sum.inr (r, t)) = 0 := by omega
                  exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun t => α (Sum.inr (r, t)))
                    (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hne', Finset.mem_univ i'⟩)).trans_eq hz)
                have hj2 : 2 ≤ j := by omega
                refine ⟨0, 0, c * L 0 ^ α (Sum.inl 0) * L 1 ^ α (Sum.inl 1), ?_⟩
                rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, hmon_eq, map_mul,
                    map_mul, hP_q, hU_prod]
                rw [Finset.prod_eq_single i (fun i' _ hne' => by rw [hrest i' hne', pow_zero, map_one])
                  (fun habs => absurd (Finset.mem_univ i) habs), hi2, hq_sq i, ← map_mul, ← map_mul]
                simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, ite_self, add_zero, zero_add,
                  hj2, ↓reduceIte, hdU2]
                congr 1; simp only [map_mul]; ring
              · push Not at hsame
                have htwo : ∃ i₁ i₂ : Fin m, i₁ ≠ i₂ ∧ 1 ≤ α (Sum.inr (r, i₁)) ∧ 1 ≤ α (Sum.inr (r, i₂)) := by
                  have h1 : ∃ i₁ : Fin m, 1 ≤ α (Sum.inr (r, i₁)) := by
                    by_contra hall; push Not at hall
                    have : dU = 0 := Finset.sum_eq_zero fun i _ => Nat.lt_one_iff.mp (hall i)
                    omega
                  obtain ⟨i₁, hi₁⟩ := h1
                  have hle1 : α (Sum.inr (r, i₁)) ≤ 1 := by
                    have hle2 := (Finset.single_le_sum (f := fun t => α (Sum.inr (r, t)))
                      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₁)).trans_eq hdU2
                    have hne2 := hsame i₁
                    omega
                  have hrest_pos : ∑ t ∈ Finset.univ.erase i₁, α (Sum.inr (r, t)) ≥ 1 := by
                    have h2 := Finset.add_sum_erase Finset.univ (fun t => α (Sum.inr (r, t))) (Finset.mem_univ i₁)
                    omega
                  have h2 : ∃ i₂ ∈ Finset.univ.erase i₁, 1 ≤ α (Sum.inr (r, i₂)) := by
                    by_contra hall; push Not at hall
                    have : ∑ t ∈ Finset.univ.erase i₁, α (Sum.inr (r, t)) = 0 :=
                      Finset.sum_eq_zero fun t ht => Nat.lt_one_iff.mp (hall t ht)
                    omega
                  obtain ⟨i₂, hi₂mem, hi₂⟩ := h2
                  exact ⟨i₁, i₂, (Finset.mem_erase.mp hi₂mem).1.symm, hi₁, hi₂⟩
                obtain ⟨i₁, i₂, hne12, h1, h2⟩ := htwo
                refine ⟨0, 0, 0, ?_⟩
                simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, ite_self, add_zero, sub_zero]
                rw [← Ideal.Quotient.eq_zero_iff_mem, hmon_eq, map_mul, map_mul, hU_prod]
                have hzero : ∏ i : Fin m, q (MvPolynomial.X (Sum.inr (r, i)) ^ α (Sum.inr (r, i))) = 0 := by
                  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁),
                      ← Finset.mul_prod_erase (Finset.univ.erase i₁) _
                        (Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ i₂⟩)]
                  have hp1 : q (MvPolynomial.X (Sum.inr (r, i₁)) ^ α (Sum.inr (r, i₁))) =
                      q (MvPolynomial.X (Sum.inr (r, i₁))) *
                        q (MvPolynomial.X (Sum.inr (r, i₁)) ^ (α (Sum.inr (r, i₁)) - 1)) := by
                    rw [← map_mul, ← pow_succ', Nat.sub_add_cancel h1]
                  have hp2 : q (MvPolynomial.X (Sum.inr (r, i₂)) ^ α (Sum.inr (r, i₂))) =
                      q (MvPolynomial.X (Sum.inr (r, i₂))) *
                        q (MvPolynomial.X (Sum.inr (r, i₂)) ^ (α (Sum.inr (r, i₂)) - 1)) := by
                    rw [← map_mul, ← pow_succ', Nat.sub_add_cancel h2]
                  rw [hp1, hp2]
                  have hpair : q (MvPolynomial.X (Sum.inr (r, i₁))) * q (MvPolynomial.X (Sum.inr (r, i₂))) = 0 := by
                    rw [← map_mul]; exact hq_mul_ne i₁ i₂ hne12
                  calc (q (MvPolynomial.X (Sum.inr (r, i₁))) * q (MvPolynomial.X (Sum.inr (r, i₁)) ^ (α (Sum.inr (r, i₁)) - 1))) *
                        ((q (MvPolynomial.X (Sum.inr (r, i₂))) * q (MvPolynomial.X (Sum.inr (r, i₂)) ^ (α (Sum.inr (r, i₂)) - 1))) *
                          ∏ x ∈ (Finset.univ.erase i₁).erase i₂, q (MvPolynomial.X (Sum.inr (r, x)) ^ α (Sum.inr (r, x))))
                      = (q (MvPolynomial.X (Sum.inr (r, i₁))) * q (MvPolynomial.X (Sum.inr (r, i₂)))) *
                        (q (MvPolynomial.X (Sum.inr (r, i₁)) ^ (α (Sum.inr (r, i₁)) - 1)) *
                          q (MvPolynomial.X (Sum.inr (r, i₂)) ^ (α (Sum.inr (r, i₂)) - 1)) *
                          ∏ x ∈ (Finset.univ.erase i₁).erase i₂, q (MvPolynomial.X (Sum.inr (r, x)) ^ α (Sum.inr (r, x)))) := by ring
                    _ = 0 := by rw [hpair, zero_mul]
                rw [hzero, mul_zero]
            · have hdU3 : 3 ≤ dU := by omega
              refine ⟨0, 0, 0, ?_⟩
              simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, ite_self, add_zero, sub_zero]
              rw [← Ideal.Quotient.eq_zero_iff_mem, hmon_eq, map_mul, map_mul, hU_prod]
              have hzero : ∏ i : Fin m, q (MvPolynomial.X (Sum.inr (r, i)) ^ α (Sum.inr (r, i))) = 0 := by
                by_cases hex3 : ∃ i : Fin m, 3 ≤ α (Sum.inr (r, i))
                · obtain ⟨i, hi3⟩ := hex3
                  apply Finset.prod_eq_zero (Finset.mem_univ i)
                  have hpow : α (Sum.inr (r, i)) = 3 + (α (Sum.inr (r, i)) - 3) := by omega
                  rw [hpow, pow_add, map_mul, hq_cube i, zero_mul]
                · push Not at hex3
                  have h1 : ∃ i₁ : Fin m, 1 ≤ α (Sum.inr (r, i₁)) := by
                    by_contra hall; push Not at hall
                    have : dU = 0 := Finset.sum_eq_zero fun i _ => Nat.lt_one_iff.mp (hall i)
                    omega
                  obtain ⟨i₁, hi₁⟩ := h1
                  have hle2 : α (Sum.inr (r, i₁)) ≤ 2 := by have := hex3 i₁; omega
                  have hrest_pos : ∑ t ∈ Finset.univ.erase i₁, α (Sum.inr (r, t)) ≥ 1 := by
                    have h2 := Finset.add_sum_erase Finset.univ (fun t => α (Sum.inr (r, t))) (Finset.mem_univ i₁)
                    omega
                  have h2 : ∃ i₂ ∈ Finset.univ.erase i₁, 1 ≤ α (Sum.inr (r, i₂)) := by
                    by_contra hall; push Not at hall
                    have : ∑ t ∈ Finset.univ.erase i₁, α (Sum.inr (r, t)) = 0 :=
                      Finset.sum_eq_zero fun t ht => Nat.lt_one_iff.mp (hall t ht)
                    omega
                  obtain ⟨i₂, hi₂mem, hi₂⟩ := h2
                  have hne12 : i₁ ≠ i₂ := (Finset.mem_erase.mp hi₂mem).1.symm
                  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁),
                      ← Finset.mul_prod_erase (Finset.univ.erase i₁) _ hi₂mem]
                  have hp1 : q (MvPolynomial.X (Sum.inr (r, i₁)) ^ α (Sum.inr (r, i₁))) =
                      q (MvPolynomial.X (Sum.inr (r, i₁))) *
                        q (MvPolynomial.X (Sum.inr (r, i₁)) ^ (α (Sum.inr (r, i₁)) - 1)) := by
                    rw [← map_mul, ← pow_succ', Nat.sub_add_cancel hi₁]
                  have hp2 : q (MvPolynomial.X (Sum.inr (r, i₂)) ^ α (Sum.inr (r, i₂))) =
                      q (MvPolynomial.X (Sum.inr (r, i₂))) *
                        q (MvPolynomial.X (Sum.inr (r, i₂)) ^ (α (Sum.inr (r, i₂)) - 1)) := by
                    rw [← map_mul, ← pow_succ', Nat.sub_add_cancel hi₂]
                  rw [hp1, hp2]
                  have hpair : q (MvPolynomial.X (Sum.inr (r, i₁))) * q (MvPolynomial.X (Sum.inr (r, i₂))) = 0 := by
                    rw [← map_mul]; exact hq_mul_ne i₁ i₂ hne12
                  calc (q (MvPolynomial.X (Sum.inr (r, i₁))) * q (MvPolynomial.X (Sum.inr (r, i₁)) ^ (α (Sum.inr (r, i₁)) - 1))) *
                        ((q (MvPolynomial.X (Sum.inr (r, i₂))) * q (MvPolynomial.X (Sum.inr (r, i₂)) ^ (α (Sum.inr (r, i₂)) - 1))) *
                          ∏ x ∈ (Finset.univ.erase i₁).erase i₂, q (MvPolynomial.X (Sum.inr (r, x)) ^ α (Sum.inr (r, x))))
                      = (q (MvPolynomial.X (Sum.inr (r, i₁))) * q (MvPolynomial.X (Sum.inr (r, i₂)))) *
                        (q (MvPolynomial.X (Sum.inr (r, i₁)) ^ (α (Sum.inr (r, i₁)) - 1)) *
                          q (MvPolynomial.X (Sum.inr (r, i₂)) ^ (α (Sum.inr (r, i₂)) - 1)) *
                          ∏ x ∈ (Finset.univ.erase i₁).erase i₂, q (MvPolynomial.X (Sum.inr (r, x)) ^ α (Sum.inr (r, x)))) := by ring
                    _ = 0 := by rw [hpair, zero_mul]
              rw [hzero, mul_zero]
    choose c0 c1 c2 hmem using fun α : h.support =>
      hmon α.1 (h.coeff α.1) (hh (MvPolynomial.mem_support_iff.mp α.2))
    refine ⟨∑ α : h.support, c0 α, fun i => ∑ α : h.support, c1 α i, ∑ α : h.support, c2 α, ?_⟩
    have hsum_mem : (∑ α : h.support,
        (MvPolynomial.monomial α.1 (h.coeff α.1) -
          (MvPolynomial.C (c0 α) * N ^ j +
           (if 1 ≤ j then ∑ i : Fin m, MvPolynomial.C (c1 α i) * N ^ (j - 1) * MvPolynomial.X (Sum.inr (r, i)) else 0) +
           (if 2 ≤ j then MvPolynomial.C (c2 α) * N ^ (j - 2) * MvPolynomial.X (Sum.inr (r, i₀)) ^ 2 else 0)))) ∈ I :=
      I.sum_mem fun α _ => hmem α
    have heq : (∑ α : h.support,
        (MvPolynomial.monomial α.1 (h.coeff α.1) -
          (MvPolynomial.C (c0 α) * N ^ j +
           (if 1 ≤ j then ∑ i : Fin m, MvPolynomial.C (c1 α i) * N ^ (j - 1) * MvPolynomial.X (Sum.inr (r, i)) else 0) +
           (if 2 ≤ j then MvPolynomial.C (c2 α) * N ^ (j - 2) * MvPolynomial.X (Sum.inr (r, i₀)) ^ 2 else 0)))) =
        h - (MvPolynomial.C (∑ α : h.support, c0 α) * N ^ j +
             (if 1 ≤ j then ∑ i : Fin m, MvPolynomial.C (∑ α : h.support, c1 α i) * N ^ (j - 1) * MvPolynomial.X (Sum.inr (r, i)) else 0) +
             (if 2 ≤ j then MvPolynomial.C (∑ α : h.support, c2 α) * N ^ (j - 2) * MvPolynomial.X (Sum.inr (r, i₀)) ^ 2 else 0)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hLHS : ∑ α : h.support, MvPolynomial.monomial α.1 (h.coeff α.1) = h := by
        rw [Finset.sum_coe_sort h.support (fun α => MvPolynomial.monomial α (h.coeff α))]
        exact h.as_sum.symm
      rw [hLHS]
      congr 1; congr 1
      · congr 1
        · rw [map_sum, Finset.sum_mul]
        · split_ifs
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_sum, Finset.sum_mul, Finset.sum_mul]
          · simp
      · split_ifs
        · rw [map_sum, Finset.sum_mul, Finset.sum_mul]
        · simp
    rwa [heq] at hsum_mem
  intro h hh
  rw [← MvPolynomial.sum_homogeneousComponent h]
  apply I.sum_mem
  intro j _
  set hj := MvPolynomial.homogeneousComponent j h
  have hj_hom : hj.IsHomogeneous j := MvPolynomial.homogeneousComponent_isHomogeneous j h
  have hj_J : evalA K (fNaturalZr (m := m) L r) hj = 0 := (mem_kerGradedEval_iff _ h).mp hh j
  obtain ⟨c0, c1, c2, hdiff⟩ := hred j hj hj_hom
  have hdiff_J : evalA K (fNaturalZr (m := m) L r)
      (hj - (MvPolynomial.C c0 * N ^ j +
             (if 1 ≤ j then ∑ i : Fin m, MvPolynomial.C (c1 i) * N ^ (j - 1) * MvPolynomial.X (Sum.inr (r, i)) else 0) +
             (if 2 ≤ j then MvPolynomial.C c2 * N ^ (j - 2) * MvPolynomial.X (Sum.inr (r, i₀)) ^ 2 else 0))) = 0 := by
    have hmemJ := hle hdiff
    have hhom_nf : (hj - (MvPolynomial.C c0 * N ^ j +
             (if 1 ≤ j then ∑ i : Fin m, MvPolynomial.C (c1 i) * N ^ (j - 1) * MvPolynomial.X (Sum.inr (r, i)) else 0) +
             (if 2 ≤ j then MvPolynomial.C c2 * N ^ (j - 2) * MvPolynomial.X (Sum.inr (r, i₀)) ^ 2 else 0))).IsHomogeneous j := by
      have h0 : (MvPolynomial.C c0 * N ^ j).IsHomogeneous j := by
        simpa using (MvPolynomial.isHomogeneous_C (VarIdx k m) c0).mul ((dualNr_isHomogeneous hL).pow j)
      refine hj_hom.sub ((h0.add ?_).add ?_)
      · split_ifs with hj1
        · apply MvPolynomial.IsHomogeneous.sum
          intro i _
          have h1 := ((MvPolynomial.isHomogeneous_C (VarIdx k m) (c1 i)).mul
            ((dualNr_isHomogeneous hL).pow (j - 1))).mul (MvPolynomial.isHomogeneous_X K (Sum.inr (r, i)))
          have : 0 + 1 * (j - 1) + 1 = j := by omega
          rwa [this] at h1
        · exact MvPolynomial.isHomogeneous_zero _ _ _
      · split_ifs with hj2
        · have h1 := ((MvPolynomial.isHomogeneous_C (VarIdx k m) c2).mul
            ((dualNr_isHomogeneous hL).pow (j - 2))).mul ((MvPolynomial.isHomogeneous_X K (Sum.inr (r, i₀))).pow 2)
          have : 0 + 1 * (j - 2) + 1 * 2 = j := by omega
          rwa [this] at h1
        · exact MvPolynomial.isHomogeneous_zero _ _ _
    have h0 := (mem_kerGradedEval_iff _ _).mp hmemJ j
    rwa [MvPolynomial.homogeneousComponent_of_mem hhom_nf, ite_eq_left rfl] at h0
  rw [map_sub, hj_J, zero_sub, neg_eq_zero] at hdiff_J
  have hnf_eval : evalA K (fNaturalZr (m := m) L r)
      (MvPolynomial.C c0 * N ^ j +
       (if 1 ≤ j then ∑ i : Fin m, MvPolynomial.C (c1 i) * N ^ (j - 1) * MvPolynomial.X (Sum.inr (r, i)) else 0) +
       (if 2 ≤ j then MvPolynomial.C c2 * N ^ (j - 2) * MvPolynomial.X (Sum.inr (r, i₀)) ^ 2 else 0)) =
      ⟨c0, fun i => if 1 ≤ j then c1 i else 0, if 2 ≤ j then c2 else 0⟩ := by
    have hN1 : evalA K (fNaturalZr (m := m) L r) N = 1 := evalA_fNaturalZr_dualNr hL r
    have hX1 : ∀ i : Fin m, evalA K (fNaturalZr (m := m) L r) (MvPolynomial.X (Sum.inr (r, i))) =
        ⟨0, Pi.single i (1 : K), 0⟩ := fun i => by simp [evalA, fNaturalZr]
    have hX2 : evalA K (fNaturalZr (m := m) L r) (MvPolynomial.X (Sum.inr (r, i₀)) ^ 2) = ⟨0, 0, 1⟩ := by
      rw [map_pow, hX1 i₀, sq]
      apply GorAlg.ext (by rw [GorAlg.mul_c0]; ring)
        (funext fun t => by rw [GorAlg.mul_c1]; simp)
      rw [GorAlg.mul_c2]; simp [sum_single_mul_single]
    have hsum1 : evalA K (fNaturalZr (m := m) L r)
        (∑ i : Fin m, MvPolynomial.C (c1 i) * N ^ (j - 1) * MvPolynomial.X (Sum.inr (r, i))) =
        ⟨0, c1, 0⟩ := by
      rw [map_sum]
      apply GorAlg.ext
      · rw [GorAlg.sum_c0]; exact Finset.sum_eq_zero fun i _ => by
          rw [map_mul, map_mul, map_pow, hN1, one_pow, mul_one, hX1 i, GorAlg.mul_c0]; simp
      · funext t
        rw [GorAlg.sum_c1, Finset.sum_eq_single t]
        · rw [map_mul, map_mul, map_pow, hN1, one_pow, mul_one, hX1 t,
              GorAlg.mul_c1, evalA, MvPolynomial.aeval_C, GorAlg.algMap_c0]; simp
        · intro i _ hne
          rw [map_mul, map_mul, map_pow, hN1, one_pow, mul_one, hX1 i,
              GorAlg.mul_c1, evalA, MvPolynomial.aeval_C, GorAlg.algMap_c0]
          simp [Pi.single_eq_of_ne (Ne.symm hne)]
        · intro habs; exact absurd (Finset.mem_univ t) habs
      · rw [GorAlg.sum_c2]; exact Finset.sum_eq_zero fun i _ => by
          rw [map_mul, map_mul, map_pow, hN1, one_pow, mul_one, hX1 i,
              GorAlg.mul_c2, evalA, MvPolynomial.aeval_C, GorAlg.algMap_c0, GorAlg.algMap_c2]
          simp [GorAlg.algMap_c1]
    rw [map_add, map_add, map_mul, map_pow, hN1, one_pow, mul_one]
    have h1' : evalA K (fNaturalZr (m := m) L r)
        (if 1 ≤ j then ∑ i : Fin m, MvPolynomial.C (c1 i) * N ^ (j - 1) * MvPolynomial.X (Sum.inr (r, i)) else 0) =
        ⟨0, fun i => if 1 ≤ j then c1 i else 0, 0⟩ := by
      split_ifs with hj1
      · simpa [hj1] using hsum1
      · simp; rfl
    have h2' : evalA K (fNaturalZr (m := m) L r)
        (if 2 ≤ j then MvPolynomial.C c2 * N ^ (j - 2) * MvPolynomial.X (Sum.inr (r, i₀)) ^ 2 else 0) =
        ⟨0, 0, if 2 ≤ j then c2 else 0⟩ := by
      split_ifs with hj2
      · rw [map_mul, map_mul, map_pow, hN1, one_pow, mul_one, hX2]
        exact GorAlg.ext (by rw [GorAlg.mul_c0]; simp)
          (funext fun i => by rw [GorAlg.mul_c1]; simp [evalA, GorAlg.algMap_c1])
          (by rw [GorAlg.mul_c2, evalA, MvPolynomial.aeval_C, GorAlg.algMap_c0]; simp [GorAlg.algMap_c1])
      · rfl
    rw [h1', h2']
    apply GorAlg.ext
    · rw [GorAlg.add_c0, GorAlg.add_c0, evalA, MvPolynomial.aeval_C, GorAlg.algMap_c0]; ring
    · funext i; rw [GorAlg.add_c1, GorAlg.add_c1, evalA, MvPolynomial.aeval_C, GorAlg.algMap_c1]; simp
    · rw [GorAlg.add_c2, GorAlg.add_c2, evalA, MvPolynomial.aeval_C, GorAlg.algMap_c2]; ring
  rw [hnf_eval] at hdiff_J
  have hc0 : c0 = 0 := congrArg GorAlg.c0 hdiff_J
  have hc1 : ∀ i, (if 1 ≤ j then c1 i else 0) = 0 := fun i =>
    congrArg (fun x : GorAlg K (Fin m) => x.c1 i) hdiff_J
  have hc2 : (if 2 ≤ j then c2 else 0) = 0 := congrArg GorAlg.c2 hdiff_J
  have hnf_zero : MvPolynomial.C c0 * N ^ j +
      (if 1 ≤ j then ∑ i : Fin m, MvPolynomial.C (c1 i) * N ^ (j - 1) * MvPolynomial.X (Sum.inr (r, i)) else 0) +
      (if 2 ≤ j then MvPolynomial.C c2 * N ^ (j - 2) * MvPolynomial.X (Sum.inr (r, i₀)) ^ 2 else 0) = 0 := by
    rw [hc0, map_zero, zero_mul, zero_add]
    have h1 : (if 1 ≤ j then ∑ i : Fin m, MvPolynomial.C (c1 i) * N ^ (j - 1) * MvPolynomial.X (Sum.inr (r, i)) else 0) = 0 := by
      split_ifs with hj1
      · apply Finset.sum_eq_zero; intro i _
        have hi := hc1 i; simp only [hj1, ↓reduceIte] at hi; simp [hi]
      · rfl
    have h2 : (if 2 ≤ j then MvPolynomial.C c2 * N ^ (j - 2) * MvPolynomial.X (Sum.inr (r, i₀)) ^ 2 else 0) = 0 := by
      split_ifs with hj2
      · simp only [hj2, ↓reduceIte] at hc2; simp [hc2]
      · rfl
    rw [h1, h2, add_zero]
  rwa [hnf_zero, sub_zero] at hdiff

private def fModuli {k m : ℕ} (d : ℕ) (L : Fin k → Fin 2 → K) (w : Fin k → Fin k × Fin m → K)
    (r : Fin k) : VarIdx k m → GorAlg K (Fin m)
  | Sum.inl i => ⟨L r i, 0, 0⟩
  | Sum.inr (s, j) =>
      if s = r then ⟨0, Pi.single j (1 : K), 0⟩
      else ⟨0, 0, ((d - 1 : ℕ) : K) / 2 * w r (s, j)⟩

private lemma fModuli_zero_eq {k m : ℕ} (d : ℕ) (L : Fin k → Fin 2 → K) (r : Fin k) :
    fModuli d L 0 r = fNaturalZr (m := m) (L r) r := by
  funext a
  cases a with
  | inl i => rfl
  | inr p =>
    rcases p with ⟨s, j⟩
    simp only [fModuli, fNaturalZr, Pi.zero_apply, mul_zero]
    split_ifs <;> rfl

private lemma isApolar_ker_fModuli [CharZero K] {k m : ℕ} {d : ℕ} (hd : 3 ≤ d)
    (L : Fin k → Fin 2 → K) (w : Fin k → Fin k × Fin m → K) (r : Fin k) :
    IsApolar (kerGradedEval K (fModuli d L w r))
      (linForm (m := m) (L r) ^ (d - 2) * quadBlock r +
        linForm (m := m) (L r) ^ (d - 1) *
          ∑ p : Fin k × Fin m, MvPolynomial.C (w r p) * MvPolynomial.X (Sum.inr p)) := by
  set F_r : MvPolynomial (VarIdx k m) K := linForm (m := m) (L r) ^ (d - 2) * quadBlock r +
    linForm (m := m) (L r) ^ (d - 1) *
      ∑ p : Fin k × Fin m, MvPolynomial.C (w r p) * MvPolynomial.X (Sum.inr p)
  have hF_hom : F_r ∈ MvPolynomial.homogeneousSubmodule (VarIdx k m) K d := by
    have hL_hom : (linForm (k := k) (m := m) (L r)).IsHomogeneous 1 := by
      have h0 : (MvPolynomial.C (L r 0) * MvPolynomial.X (Sum.inl 0 : VarIdx k m)).IsHomogeneous 1 := by
        simpa using (MvPolynomial.isHomogeneous_C (VarIdx k m) (L r 0)).mul
          (MvPolynomial.isHomogeneous_X K (Sum.inl 0 : VarIdx k m))
      have h1 : (MvPolynomial.C (L r 1) * MvPolynomial.X (Sum.inl 1 : VarIdx k m)).IsHomogeneous 1 := by
        simpa using (MvPolynomial.isHomogeneous_C (VarIdx k m) (L r 1)).mul
          (MvPolynomial.isHomogeneous_X K (Sum.inl 1 : VarIdx k m))
      exact h0.add h1
    have hQ_hom : (quadBlock (K := K) (k := k) (m := m) r).IsHomogeneous 2 := by
      apply MvPolynomial.IsHomogeneous.sum
      intro i _
      have h := (MvPolynomial.isHomogeneous_X K (Sum.inr (r, i) : VarIdx k m)).pow 2
      simpa using h
    have hW_hom : (∑ p : Fin k × Fin m, MvPolynomial.C (w r p) *
        MvPolynomial.X (Sum.inr p : VarIdx k m)).IsHomogeneous 1 := by
      apply MvPolynomial.IsHomogeneous.sum
      intro p _
      have h := (MvPolynomial.isHomogeneous_C (VarIdx k m) (w r p)).mul
        (MvPolynomial.isHomogeneous_X K (Sum.inr p : VarIdx k m))
      simpa using h
    refine MvPolynomial.IsHomogeneous.add ?_ ?_
    · have h := (hL_hom.pow (d - 2)).mul hQ_hom
      have : 1 * (d - 2) + 2 = d := by omega
      rwa [this] at h
    · have h := (hL_hom.pow (d - 1)).mul hW_hom
      have : 1 * (d - 1) + 1 = d := by omega
      rwa [this] at h
  let Λ : GorAlg K (Fin m) →ₗ[K] K :=
    { toFun := fun x =>
        ((d - 1).factorial : K) * (∑ i : Fin m, x.c1 i * w r (r, i)) +
          2 * ((d - 2).factorial : K) * x.c2
      map_add' := fun x y => by
        rw [GorAlg.add_c2]
        have hsum : ∑ i : Fin m, (x + y).c1 i * w r (r, i) =
            (∑ i : Fin m, x.c1 i * w r (r, i)) + ∑ i : Fin m, y.c1 i * w r (r, i) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by rw [GorAlg.add_c1, right_distrib]
        rw [hsum]; ring
      map_smul' := fun c x => by
        change ((d - 1).factorial : K) * (∑ i : Fin m, (c * x.c1 i) * w r (r, i)) +
            2 * ((d - 2).factorial : K) * (c * x.c2) =
          c * (((d - 1).factorial : K) * (∑ i : Fin m, x.c1 i * w r (r, i)) +
            2 * ((d - 2).factorial : K) * x.c2)
        have hsum : ∑ i : Fin m, c * x.c1 i * w r (r, i) =
            c * ∑ i : Fin m, x.c1 i * w r (r, i) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [hsum]; ring }
  have hkey_mon : ∀ α : VarIdx k m →₀ ℕ, Finsupp.weight (1 : VarIdx k m → ℕ) α = d →
      MvPolynomial.constantCoeff (apolarMonomial α F_r) =
        Λ (evalA K (fModuli d L w r) (MvPolynomial.monomial α 1)) := by
    intro α hdeg
    have hdeg_split : α (Sum.inl 0) + α (Sum.inl 1) + ∑ p : Fin k × Fin m, α (Sum.inr p) = d := by
      rw [weight1_eq_fintype_sum, Fintype.sum_sum_type, Fin.sum_univ_two] at hdeg
      exact hdeg
    set dU := ∑ p : Fin k × Fin m, α (Sum.inr p)
    rw [constantCoeff_apolarMonomial]
    have hlin_pow : ∀ (n : ℕ), linForm (k := k) (m := m) (L r) ^ n =
        ∑ a ∈ Finset.range (n + 1),
          MvPolynomial.monomial
            (Finsupp.single (Sum.inl 0) a + Finsupp.single (Sum.inl 1) (n - a))
            ((n.choose a : K) * L r 0 ^ a * L r 1 ^ (n - a)) := by
      intro n
      unfold linForm
      rw [add_pow]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_pow, mul_pow, ← map_pow, ← map_pow, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
          MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial,
          mul_comm (MvPolynomial.monomial _ _), ← map_natCast MvPolynomial.C,
          MvPolynomial.C_mul_monomial]
      congr 1; ring
    have hcoeff_lin_mul : ∀ (n : ℕ) (β : VarIdx k m →₀ ℕ),
        (β (Sum.inl 0) = 0 ∧ β (Sum.inl 1) = 0) →
        (linForm (k := k) (m := m) (L r) ^ n * MvPolynomial.monomial β 1).coeff α =
          if α (Sum.inl 0) + α (Sum.inl 1) = n ∧ ∀ p, α (Sum.inr p) = β (Sum.inr p) then
            ((n.choose (α (Sum.inl 0)) : K) * L r 0 ^ α (Sum.inl 0) * L r 1 ^ α (Sum.inl 1))
          else 0 := by
      intro n β ⟨hβ0, hβ1⟩
      rw [hlin_pow n, Finset.sum_mul, MvPolynomial.coeff_sum]
      split_ifs with hcond
      · obtain ⟨hP, hU⟩ := hcond
        have ha_mem : α (Sum.inl 0) ∈ Finset.range (n + 1) :=
          Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single (α (Sum.inl 0))]
        · rw [MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial, ite_eq_left]
          · have hsub : n - α (Sum.inl 0) = α (Sum.inl 1) := by omega
            rw [hsub]
          · ext v; cases v with
            | inl i => fin_cases i <;> simp [hβ0, hβ1]; omega
            | inr p => simp [hU p]
        · intro a _ hne
          rw [MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial, ite_eq_right]
          intro heq
          have h0 := congrArg (fun f : VarIdx k m →₀ ℕ => f (Sum.inl 0)) heq
          simp [hβ0] at h0
          exact hne h0
        · intro habs; exact absurd ha_mem habs
      · apply Finset.sum_eq_zero
        intro a ha
        have hale : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        rw [MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial, ite_eq_right]
        intro heq
        apply hcond
        have h0 := congrArg (fun f : VarIdx k m →₀ ℕ => f (Sum.inl 0)) heq
        have h1 := congrArg (fun f : VarIdx k m →₀ ℕ => f (Sum.inl 1)) heq
        simp [hβ0, hβ1] at h0 h1
        refine ⟨by omega, fun p => ?_⟩
        have hp := congrArg (fun f : VarIdx k m →₀ ℕ => f (Sum.inr p)) heq
        simpa using hp.symm
    have heval_mon : evalA K (fModuli d L w r) (MvPolynomial.monomial α 1) =
        ⟨L r 0 ^ α (Sum.inl 0) * L r 1 ^ α (Sum.inl 1), 0, 0⟩ *
          ∏ p : Fin k × Fin m, (fModuli d L w r (Sum.inr p)) ^ α (Sum.inr p) := by
      simp only [evalA, MvPolynomial.aeval_monomial, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type, Fin.prod_univ_two]
      congr 1
      have hpow0 : ∀ (c : K) (n : ℕ), (⟨c, 0, 0⟩ : GorAlg K (Fin m)) ^ n = ⟨c ^ n, 0, 0⟩ := by
        intro c n; induction n with
        | zero => simp [pow_zero]; rfl
        | succ n ih =>
          rw [pow_succ, ih, pow_succ]
          exact GorAlg.ext (by rw [GorAlg.mul_c0])
            (funext fun i => by rw [GorAlg.mul_c1]; simp)
            (by rw [GorAlg.mul_c2]; simp)
      rw [fModuli, fModuli, hpow0, hpow0]
      exact GorAlg.ext (by rw [GorAlg.mul_c0])
        (funext fun i => by rw [GorAlg.mul_c1]; simp)
        (by rw [GorAlg.mul_c2]; simp)
    have hfac_prod : (∏ a ∈ α.support, ((α a).factorial : K)) =
        ((α (Sum.inl 0)).factorial : K) * ((α (Sum.inl 1)).factorial : K) *
          ∏ p : Fin k × Fin m, ((α (Sum.inr p)).factorial : K) := by
      have h1 : (∏ a ∈ α.support, ((α a).factorial : K)) = ∏ a : VarIdx k m, ((α a).factorial : K) := by
        apply Finset.prod_subset (Finset.subset_univ _)
        intro a _ ha; simp [Finsupp.notMem_support_iff.mp ha]
      rw [h1, Fintype.prod_sum_type, Fin.prod_univ_two]
    have hchoose_fac : ∀ n a b : ℕ, a + b = n →
        (n.choose a : K) * (a.factorial : K) * (b.factorial : K) = (n.factorial : K) := by
      intro n a b hab
      have hnat : n.choose a * a.factorial * b.factorial = n.factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (show a ≤ n by omega)
        have hsub : n - a = b := by omega
        rwa [hsub] at this
      exact_mod_cast hnat
    by_cases hdU0 : dU = 0
    · have hall0 : ∀ p, α (Sum.inr p) = 0 := fun p =>
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun p => α (Sum.inr p))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)).trans_eq hdU0)
      have hLHS : F_r.coeff α = 0 := by
        simp only [F_r, quadBlock, Finset.mul_sum, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
        · intro p _
          have hrew : linForm (L r) ^ (d - 1) * (MvPolynomial.C (w r p) * MvPolynomial.X (Sum.inr p)) =
              w r p • (linForm (L r) ^ (d - 1) * MvPolynomial.monomial (Finsupp.single (Sum.inr p) 1) 1) := by
            rw [MvPolynomial.X, MvPolynomial.smul_eq_C_mul]; ring
          rw [hrew, MvPolynomial.coeff_smul, hcoeff_lin_mul _ _ ⟨by simp, by simp⟩, ite_eq_right]
          · simp
          · rintro ⟨_, hU⟩; have := hU p; simp [hall0 p] at this
        · intro i _
          have hrew : linForm (L r) ^ (d - 2) * MvPolynomial.X (Sum.inr (r, i)) ^ 2 =
              linForm (L r) ^ (d - 2) * MvPolynomial.monomial (Finsupp.single (Sum.inr (r, i)) 2) 1 := by
            rw [MvPolynomial.X_pow_eq_monomial]
          rw [hrew, hcoeff_lin_mul _ _ ⟨by simp, by simp⟩, ite_eq_right]
          rintro ⟨_, hU⟩; have := hU (r, i); simp [hall0 (r, i)] at this
      rw [hLHS, zero_mul, heval_mon]
      have h1 : ∏ p : Fin k × Fin m, fModuli d L w r (Sum.inr p) ^ α (Sum.inr p) = 1 :=
        Finset.prod_eq_one fun p _ => by rw [hall0 p, pow_zero]
      rw [h1, mul_one]
      simp [Λ]
    · by_cases hdU1 : dU = 1
      · have hex : ∃ p₀ : Fin k × Fin m, α (Sum.inr p₀) = 1 ∧ ∀ p ≠ p₀, α (Sum.inr p) = 0 := by
          have hne : ∃ p₀, α (Sum.inr p₀) ≠ 0 := by
            by_contra hall; push Not at hall
            exact hdU0 (Finset.sum_eq_zero fun p _ => hall p)
          obtain ⟨p₀, hp₀⟩ := hne
          have hle1 : α (Sum.inr p₀) ≤ 1 :=
            (Finset.single_le_sum (f := fun p => α (Sum.inr p))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ p₀)).trans_eq hdU1
          have hp1 : α (Sum.inr p₀) = 1 := by omega
          refine ⟨p₀, hp1, fun p hne' => ?_⟩
          have h2 := Finset.add_sum_erase Finset.univ (fun p => α (Sum.inr p)) (Finset.mem_univ p₀)
          have hz : ∑ p ∈ Finset.univ.erase p₀, α (Sum.inr p) = 0 := by omega
          exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun p => α (Sum.inr p))
            (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hne', Finset.mem_univ p⟩)).trans_eq hz)
        obtain ⟨⟨s₀, j₀⟩, hp1, hrest⟩ := hex
        have hP_deg : α (Sum.inl 0) + α (Sum.inl 1) = d - 1 := by omega
        have hLHS_Q : (linForm (m := m) (L r) ^ (d - 2) * quadBlock r).coeff α = 0 := by
          rw [quadBlock, Finset.mul_sum, MvPolynomial.coeff_sum]
          apply Finset.sum_eq_zero; intro i _
          rw [MvPolynomial.X_pow_eq_monomial, hcoeff_lin_mul _ _ ⟨by simp, by simp⟩, ite_eq_right]
          rintro ⟨hP, _⟩; omega
        have hLHS_W : (linForm (m := m) (L r) ^ (d - 1) *
            ∑ p : Fin k × Fin m, MvPolynomial.C (w r p) * MvPolynomial.X (Sum.inr p)).coeff α =
            w r (s₀, j₀) * (((d - 1).choose (α (Sum.inl 0)) : K) *
              L r 0 ^ α (Sum.inl 0) * L r 1 ^ α (Sum.inl 1)) := by
          rw [Finset.mul_sum, MvPolynomial.coeff_sum]
          rw [Finset.sum_eq_single (s₀, j₀)]
          · have hrew : linForm (L r) ^ (d - 1) *
                (MvPolynomial.C (w r (s₀, j₀)) * MvPolynomial.X (Sum.inr (s₀, j₀))) =
                w r (s₀, j₀) • (linForm (L r) ^ (d - 1) *
                  MvPolynomial.monomial (Finsupp.single (Sum.inr (s₀, j₀)) 1) 1) := by
              rw [MvPolynomial.X, MvPolynomial.smul_eq_C_mul]; ring
            rw [hrew, MvPolynomial.coeff_smul, smul_eq_mul,
                hcoeff_lin_mul _ _ ⟨by simp, by simp⟩, ite_eq_left]
            refine ⟨hP_deg, fun p => ?_⟩
            by_cases hp : p = (s₀, j₀)
            · subst hp; simp [hp1]
            · rw [hrest p hp, Finsupp.single_eq_of_ne (by simpa using hp)]
          · intro p _ hne
            have hrew : linForm (L r) ^ (d - 1) * (MvPolynomial.C (w r p) * MvPolynomial.X (Sum.inr p)) =
                w r p • (linForm (L r) ^ (d - 1) *
                  MvPolynomial.monomial (Finsupp.single (Sum.inr p) 1) 1) := by
              rw [MvPolynomial.X, MvPolynomial.smul_eq_C_mul]; ring
            rw [hrew, MvPolynomial.coeff_smul, hcoeff_lin_mul _ _ ⟨by simp, by simp⟩, ite_eq_right]
            · simp
            · rintro ⟨_, hU⟩; have := hU p; simp [hrest p hne] at this
          · intro habs; exact absurd (Finset.mem_univ (s₀, j₀)) habs
        have hUfac : ∏ p : Fin k × Fin m, ((α (Sum.inr p)).factorial : K) = 1 := by
          rw [Finset.prod_eq_single (s₀, j₀)
            (fun p _ hne => by simp [hrest p hne])
            (fun habs => absurd (Finset.mem_univ _) habs)]
          simp [hp1]
        have hLHS : F_r.coeff α * ∏ a ∈ α.support, ((α a).factorial : K) =
            ((d - 1).factorial : K) * w r (s₀, j₀) *
              L r 0 ^ α (Sum.inl 0) * L r 1 ^ α (Sum.inl 1) := by
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hLHS_Q, zero_add, hLHS_W, hfac_prod, hUfac, mul_one]
          have hc := hchoose_fac (d - 1) (α (Sum.inl 0)) (α (Sum.inl 1)) hP_deg
          calc w r (s₀, j₀) * (((d - 1).choose (α (Sum.inl 0)) : K) *
                L r 0 ^ α (Sum.inl 0) * L r 1 ^ α (Sum.inl 1)) *
                (((α (Sum.inl 0)).factorial : K) * ((α (Sum.inl 1)).factorial : K))
              = (((d - 1).choose (α (Sum.inl 0)) : K) * ((α (Sum.inl 0)).factorial : K) *
                  ((α (Sum.inl 1)).factorial : K)) * w r (s₀, j₀) *
                  L r 0 ^ α (Sum.inl 0) * L r 1 ^ α (Sum.inl 1) := by ring
            _ = _ := by rw [hc]
        rw [hLHS, heval_mon]
        rw [Finset.prod_eq_single (s₀, j₀)
          (fun p _ hne => by rw [hrest p hne, pow_zero])
          (fun habs => absurd (Finset.mem_univ _) habs), hp1, pow_one]
        by_cases hs : s₀ = r
        · subst hs
          simp only [fModuli, ↓reduceIte, Λ, LinearMap.coe_mk, AddHom.coe_mk]
          have hc1 : ∀ i : Fin m,
              ((⟨L s₀ 0 ^ α (Sum.inl 0) * L s₀ 1 ^ α (Sum.inl 1), 0, 0⟩ : GorAlg K (Fin m)) *
                ⟨0, Pi.single j₀ (1 : K), 0⟩).c1 i =
              if i = j₀ then L s₀ 0 ^ α (Sum.inl 0) * L s₀ 1 ^ α (Sum.inl 1) else 0 := by
            intro i
            rw [GorAlg.mul_c1]
            by_cases hi : i = j₀ <;> simp [hi]
          have hc2 : ((⟨L s₀ 0 ^ α (Sum.inl 0) * L s₀ 1 ^ α (Sum.inl 1), 0, 0⟩ : GorAlg K (Fin m)) *
              ⟨0, Pi.single j₀ (1 : K), 0⟩).c2 = 0 := by
            rw [GorAlg.mul_c2]; simp
          simp_rw [hc1, hc2, mul_zero, add_zero]
          rw [Finset.sum_eq_single j₀ (fun i _ hne => by simp [hne])
            (fun habs => absurd (Finset.mem_univ j₀) habs)]
          simp only [↓reduceIte]; ring
        · simp only [fModuli, hs, ↓reduceIte, Λ, LinearMap.coe_mk, AddHom.coe_mk]
          have hc1 : ∀ i : Fin m,
              ((⟨L r 0 ^ α (Sum.inl 0) * L r 1 ^ α (Sum.inl 1), 0, 0⟩ : GorAlg K (Fin m)) *
                ⟨0, 0, ((d - 1 : ℕ) : K) / 2 * w r (s₀, j₀)⟩).c1 i = 0 := by
            intro i; rw [GorAlg.mul_c1]; simp
          have hc2 : ((⟨L r 0 ^ α (Sum.inl 0) * L r 1 ^ α (Sum.inl 1), 0, 0⟩ : GorAlg K (Fin m)) *
              ⟨0, 0, ((d - 1 : ℕ) : K) / 2 * w r (s₀, j₀)⟩).c2 =
              L r 0 ^ α (Sum.inl 0) * L r 1 ^ α (Sum.inl 1) *
                (((d - 1 : ℕ) : K) / 2 * w r (s₀, j₀)) := by
            rw [GorAlg.mul_c2]; simp
          simp_rw [hc1, hc2, zero_mul, Finset.sum_const_zero, mul_zero, zero_add]
          have hfac_step : ((d - 1).factorial : K) = ((d - 1 : ℕ) : K) * ((d - 2).factorial : K) := by
            have hnat : (d - 1).factorial = (d - 1) * (d - 2).factorial := by
              have hsub : d - 1 = (d - 2) + 1 := by omega
              rw [hsub, Nat.factorial_succ]
            exact_mod_cast hnat
          rw [hfac_step]
          have h2ne : (2 : K) ≠ 0 := two_ne_zero
          field_simp [h2ne]
      · by_cases hdU2 : dU = 2
        · have hP_deg : α (Sum.inl 0) + α (Sum.inl 1) = d - 2 := by omega
          have hLHS_W : (linForm (m := m) (L r) ^ (d - 1) *
              ∑ p : Fin k × Fin m, MvPolynomial.C (w r p) * MvPolynomial.X (Sum.inr p)).coeff α = 0 := by
            rw [Finset.mul_sum, MvPolynomial.coeff_sum]
            apply Finset.sum_eq_zero; intro p _
            have hrew : linForm (L r) ^ (d - 1) * (MvPolynomial.C (w r p) * MvPolynomial.X (Sum.inr p)) =
                w r p • (linForm (L r) ^ (d - 1) *
                  MvPolynomial.monomial (Finsupp.single (Sum.inr p) 1) 1) := by
              rw [MvPolynomial.X, MvPolynomial.smul_eq_C_mul]; ring
            rw [hrew, MvPolynomial.coeff_smul, hcoeff_lin_mul _ _ ⟨by simp, by simp⟩, ite_eq_right]
            · simp
            · rintro ⟨hP, _⟩; omega
          by_cases hsame : ∃ i₀ : Fin m, α (Sum.inr (r, i₀)) = 2
          · obtain ⟨i₀, hi₀⟩ := hsame
            have hrest : ∀ p ≠ (r, i₀), α (Sum.inr p) = 0 := by
              intro p hne
              have h2 := Finset.add_sum_erase Finset.univ (fun q => α (Sum.inr q)) (Finset.mem_univ (r, i₀))
              have hz : ∑ q ∈ Finset.univ.erase (r, i₀), α (Sum.inr q) = 0 := by omega
              exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun q => α (Sum.inr q))
                (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ p⟩)).trans_eq hz)
            have hLHS_Q : (linForm (m := m) (L r) ^ (d - 2) * quadBlock r).coeff α =
                ((d - 2).choose (α (Sum.inl 0)) : K) * L r 0 ^ α (Sum.inl 0) * L r 1 ^ α (Sum.inl 1) := by
              rw [quadBlock, Finset.mul_sum, MvPolynomial.coeff_sum]
              rw [Finset.sum_eq_single i₀]
              · rw [MvPolynomial.X_pow_eq_monomial, hcoeff_lin_mul _ _ ⟨by simp, by simp⟩, ite_eq_left]
                refine ⟨hP_deg, fun p => ?_⟩
                by_cases hp : p = (r, i₀)
                · subst hp; simp [hi₀]
                · rw [hrest p hp, Finsupp.single_eq_of_ne (by simpa using hp)]
              · intro i _ hne
                rw [MvPolynomial.X_pow_eq_monomial, hcoeff_lin_mul _ _ ⟨by simp, by simp⟩, ite_eq_right]
                rintro ⟨_, hU⟩
                have := hU (r, i)
                have hne' : (r, i) ≠ (r, i₀) := fun h => hne (congrArg Prod.snd h)
                simp [hrest (r, i) hne'] at this
              · intro habs; exact absurd (Finset.mem_univ i₀) habs
            have hUfac : ∏ p : Fin k × Fin m, ((α (Sum.inr p)).factorial : K) = 2 := by
              rw [Finset.prod_eq_single (r, i₀)
                (fun p _ hne => by simp [hrest p hne])
                (fun habs => absurd (Finset.mem_univ _) habs), hi₀]
              norm_num
            have hLHS : F_r.coeff α * ∏ a ∈ α.support, ((α a).factorial : K) =
                2 * ((d - 2).factorial : K) * L r 0 ^ α (Sum.inl 0) * L r 1 ^ α (Sum.inl 1) := by
              rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hLHS_W, add_zero, hLHS_Q, hfac_prod, hUfac]
              have hc := hchoose_fac (d - 2) (α (Sum.inl 0)) (α (Sum.inl 1)) hP_deg
              calc ((d - 2).choose (α (Sum.inl 0)) : K) * L r 0 ^ α (Sum.inl 0) * L r 1 ^ α (Sum.inl 1) *
                    (((α (Sum.inl 0)).factorial : K) * ((α (Sum.inl 1)).factorial : K) * 2)
                  = 2 * (((d - 2).choose (α (Sum.inl 0)) : K) * ((α (Sum.inl 0)).factorial : K) *
                      ((α (Sum.inl 1)).factorial : K)) * L r 0 ^ α (Sum.inl 0) * L r 1 ^ α (Sum.inl 1) := by ring
                _ = _ := by rw [hc]
            rw [hLHS, heval_mon]
            rw [Finset.prod_eq_single (r, i₀)
              (fun p _ hne => by rw [hrest p hne, pow_zero])
              (fun habs => absurd (Finset.mem_univ _) habs), hi₀]
            have hsq : fModuli d L w r (Sum.inr (r, i₀)) ^ 2 = ⟨0, 0, 1⟩ := by
              simp only [fModuli, ↓reduceIte, sq]
              apply GorAlg.ext (by rw [GorAlg.mul_c0]; ring)
                (funext fun i => by rw [GorAlg.mul_c1]; simp)
              rw [GorAlg.mul_c2]; simp [sum_single_mul_single]
            rw [hsq]
            have hmul : (⟨L r 0 ^ α (Sum.inl 0) * L r 1 ^ α (Sum.inl 1), 0, 0⟩ : GorAlg K (Fin m)) *
                ⟨0, 0, 1⟩ = ⟨0, 0, L r 0 ^ α (Sum.inl 0) * L r 1 ^ α (Sum.inl 1)⟩ :=
              GorAlg.ext (by rw [GorAlg.mul_c0]; ring)
                (funext fun i => by rw [GorAlg.mul_c1]; simp)
                (by rw [GorAlg.mul_c2]; simp)
            rw [hmul]
            simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, zero_mul,
              Finset.sum_const_zero, mul_zero, zero_add]
            ring
          · push Not at hsame
            have hLHS_Q : (linForm (m := m) (L r) ^ (d - 2) * quadBlock r).coeff α = 0 := by
              rw [quadBlock, Finset.mul_sum, MvPolynomial.coeff_sum]
              apply Finset.sum_eq_zero; intro i _
              rw [MvPolynomial.X_pow_eq_monomial, hcoeff_lin_mul _ _ ⟨by simp, by simp⟩, ite_eq_right]
              rintro ⟨_, hU⟩
              have := hU (r, i)
              simp at this
              exact hsame i this
            rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hLHS_Q, hLHS_W, add_zero, zero_mul, heval_mon]
            have hUprod0 : ∏ p : Fin k × Fin m, fModuli d L w r (Sum.inr p) ^ α (Sum.inr p) = 0 := by
              by_cases hex2 : ∃ p : Fin k × Fin m, α (Sum.inr p) = 2
              · obtain ⟨⟨s, j⟩, hp2⟩ := hex2
                have hne : s ≠ r := fun heq => hsame j (heq ▸ hp2)
                apply Finset.prod_eq_zero (Finset.mem_univ (s, j))
                rw [hp2, sq]
                simp only [fModuli, hne, ↓reduceIte]
                exact GorAlg.ext (by rw [GorAlg.mul_c0, GorAlg.zero_c0]; ring)
                  (funext fun i => by rw [GorAlg.mul_c1, GorAlg.zero_c1]; simp)
                  (by rw [GorAlg.mul_c2, GorAlg.zero_c2]; simp)
              · push Not at hex2
                have h1 : ∃ p₁ : Fin k × Fin m, 1 ≤ α (Sum.inr p₁) := by
                  by_contra hall; push Not at hall
                  exact hdU0 (Finset.sum_eq_zero fun p _ => Nat.lt_one_iff.mp (hall p))
                obtain ⟨p₁, hp₁⟩ := h1
                have hle1 : α (Sum.inr p₁) ≤ 1 := by
                  have hle2 := (Finset.single_le_sum (f := fun p => α (Sum.inr p))
                    (fun _ _ => Nat.zero_le _) (Finset.mem_univ p₁)).trans_eq hdU2
                  have := hex2 p₁; omega
                have hrest_pos : ∑ q ∈ Finset.univ.erase p₁, α (Sum.inr q) ≥ 1 := by
                  have h2 := Finset.add_sum_erase Finset.univ (fun q => α (Sum.inr q)) (Finset.mem_univ p₁)
                  omega
                have h2 : ∃ p₂ ∈ Finset.univ.erase p₁, 1 ≤ α (Sum.inr p₂) := by
                  by_contra hall; push Not at hall
                  have : ∑ q ∈ Finset.univ.erase p₁, α (Sum.inr q) = 0 :=
                    Finset.sum_eq_zero fun q hq => Nat.lt_one_iff.mp (hall q hq)
                  omega
                obtain ⟨p₂, hp₂mem, hp₂⟩ := h2
                have hne12 : p₁ ≠ p₂ := (Finset.mem_erase.mp hp₂mem).1.symm
                have hmul0 : fModuli d L w r (Sum.inr p₁) * fModuli d L w r (Sum.inr p₂) = 0 := by
                  rcases p₁ with ⟨s₁, j₁⟩; rcases p₂ with ⟨s₂, j₂⟩
                  simp only [fModuli]
                  split_ifs with h1r h2r h2r
                  · subst h1r; subst h2r
                    have hjne : j₁ ≠ j₂ := fun h => hne12 (by subst h; rfl)
                    apply GorAlg.ext (by rw [GorAlg.mul_c0, GorAlg.zero_c0]; ring)
                      (funext fun i => by rw [GorAlg.mul_c1, GorAlg.zero_c1]; simp)
                    rw [GorAlg.mul_c2, GorAlg.zero_c2]; simp [sum_single_mul_single, hjne]
                  · exact GorAlg.ext (by rw [GorAlg.mul_c0, GorAlg.zero_c0]; ring)
                      (funext fun i => by rw [GorAlg.mul_c1, GorAlg.zero_c1]; simp)
                      (by rw [GorAlg.mul_c2, GorAlg.zero_c2]; simp)
                  · exact GorAlg.ext (by rw [GorAlg.mul_c0, GorAlg.zero_c0]; ring)
                      (funext fun i => by rw [GorAlg.mul_c1, GorAlg.zero_c1]; simp)
                      (by rw [GorAlg.mul_c2, GorAlg.zero_c2]; simp)
                  · exact GorAlg.ext (by rw [GorAlg.mul_c0, GorAlg.zero_c0]; ring)
                      (funext fun i => by rw [GorAlg.mul_c1, GorAlg.zero_c1]; simp)
                      (by rw [GorAlg.mul_c2, GorAlg.zero_c2]; simp)
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p₁),
                    ← Finset.mul_prod_erase (Finset.univ.erase p₁) _ hp₂mem]
                have hpow1 : fModuli d L w r (Sum.inr p₁) ^ α (Sum.inr p₁) =
                    fModuli d L w r (Sum.inr p₁) * fModuli d L w r (Sum.inr p₁) ^ (α (Sum.inr p₁) - 1) := by
                  rw [← pow_succ', Nat.sub_add_cancel hp₁]
                have hpow2 : fModuli d L w r (Sum.inr p₂) ^ α (Sum.inr p₂) =
                    fModuli d L w r (Sum.inr p₂) * fModuli d L w r (Sum.inr p₂) ^ (α (Sum.inr p₂) - 1) := by
                  rw [← pow_succ', Nat.sub_add_cancel hp₂]
                rw [hpow1, hpow2]
                calc (fModuli d L w r (Sum.inr p₁) * fModuli d L w r (Sum.inr p₁) ^ (α (Sum.inr p₁) - 1)) *
                      ((fModuli d L w r (Sum.inr p₂) * fModuli d L w r (Sum.inr p₂) ^ (α (Sum.inr p₂) - 1)) *
                        ∏ x ∈ (Finset.univ.erase p₁).erase p₂, fModuli d L w r (Sum.inr x) ^ α (Sum.inr x))
                    = (fModuli d L w r (Sum.inr p₁) * fModuli d L w r (Sum.inr p₂)) *
                      (fModuli d L w r (Sum.inr p₁) ^ (α (Sum.inr p₁) - 1) *
                        fModuli d L w r (Sum.inr p₂) ^ (α (Sum.inr p₂) - 1) *
                        ∏ x ∈ (Finset.univ.erase p₁).erase p₂, fModuli d L w r (Sum.inr x) ^ α (Sum.inr x)) := by ring
                  _ = 0 := by rw [hmul0, zero_mul]
            rw [hUprod0, mul_zero, map_zero]
        · have hdU3 : 3 ≤ dU := by omega
          have hLHS_Q : (linForm (m := m) (L r) ^ (d - 2) * quadBlock r).coeff α = 0 := by
            rw [quadBlock, Finset.mul_sum, MvPolynomial.coeff_sum]
            apply Finset.sum_eq_zero; intro i _
            rw [MvPolynomial.X_pow_eq_monomial, hcoeff_lin_mul _ _ ⟨by simp, by simp⟩, ite_eq_right]
            rintro ⟨hP, _⟩; omega
          have hLHS_W : (linForm (m := m) (L r) ^ (d - 1) *
              ∑ p : Fin k × Fin m, MvPolynomial.C (w r p) * MvPolynomial.X (Sum.inr p)).coeff α = 0 := by
            rw [Finset.mul_sum, MvPolynomial.coeff_sum]
            apply Finset.sum_eq_zero; intro p _
            have hrew : linForm (L r) ^ (d - 1) * (MvPolynomial.C (w r p) * MvPolynomial.X (Sum.inr p)) =
                w r p • (linForm (L r) ^ (d - 1) *
                  MvPolynomial.monomial (Finsupp.single (Sum.inr p) 1) 1) := by
              rw [MvPolynomial.X, MvPolynomial.smul_eq_C_mul]; ring
            rw [hrew, MvPolynomial.coeff_smul, hcoeff_lin_mul _ _ ⟨by simp, by simp⟩, ite_eq_right]
            · simp
            · rintro ⟨hP, _⟩; omega
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hLHS_Q, hLHS_W, add_zero, zero_mul, heval_mon]
          have hUmem : ∏ p : Fin k × Fin m, fModuli d L w r (Sum.inr p) ^ α (Sum.inr p) ∈
              IsLocalRing.maximalIdeal (GorAlg K (Fin m)) ^ dU := by
            have hsub : ∀ p : Fin k × Fin m,
                fModuli d L w r (Sum.inr p) ^ α (Sum.inr p) ∈
                  IsLocalRing.maximalIdeal (GorAlg K (Fin m)) ^ α (Sum.inr p) := by
              intro p
              apply Ideal.pow_mem_pow
              rw [gorAlg_mem_maxIdeal_iff]
              rcases p with ⟨s, j⟩
              simp only [fModuli]; split_ifs <;> rfl
            clear hdU3 hdU2 hdU1 hdU0 hLHS_Q hLHS_W hdeg hdeg_split heval_mon
            have hprod_mem : ∀ s : Finset (Fin k × Fin m),
                ∏ p ∈ s, fModuli d L w r (Sum.inr p) ^ α (Sum.inr p) ∈
                  IsLocalRing.maximalIdeal (GorAlg K (Fin m)) ^ (∑ p ∈ s, α (Sum.inr p)) := by
              intro s
              induction s using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
                exact Ideal.mul_mem_mul (hsub a) ih
            exact hprod_mem Finset.univ
          have hU0 : ∏ p : Fin k × Fin m, fModuli d L w r (Sum.inr p) ^ α (Sum.inr p) = 0 := by
            have hle : IsLocalRing.maximalIdeal (GorAlg K (Fin m)) ^ dU ≤
                IsLocalRing.maximalIdeal (GorAlg K (Fin m)) ^ 3 :=
              Ideal.pow_le_pow_right hdU3
            have h3 := hle hUmem
            have hcube : ∀ x ∈ IsLocalRing.maximalIdeal (GorAlg K (Fin m)) ^ 3, x = 0 := by
              intro x hx
              rw [pow_succ, sq] at hx
              refine Submodule.mul_induction_on hx ?_ ?_
              · intro a ha b hb
                rw [gorAlg_mem_maxIdeal_iff] at hb
                have ha01 : a.c0 = 0 ∧ a.c1 = 0 := by
                  refine Submodule.mul_induction_on ha ?_ ?_
                  · intro u hu v hv
                    rw [gorAlg_mem_maxIdeal_iff] at hu hv
                    exact ⟨by rw [GorAlg.mul_c0, hu, zero_mul],
                           funext fun i => by rw [GorAlg.mul_c1, hu, hv]; simp⟩
                  · intro u v hu hv
                    exact ⟨by rw [GorAlg.add_c0, hu.1, hv.1, add_zero],
                           funext fun i => by rw [GorAlg.add_c1, hu.2, hv.2]; simp⟩
                exact GorAlg.ext (by rw [GorAlg.mul_c0, ha01.1, zero_mul, GorAlg.zero_c0])
                  (funext fun i => by rw [GorAlg.mul_c1, ha01.1, hb, GorAlg.zero_c1]; ring)
                  (by rw [GorAlg.mul_c2, ha01.1, hb, ha01.2, GorAlg.zero_c2]; simp)
              · intro a b ha hb; simp [ha, hb]
            exact hcube _ h3
          rw [hU0, mul_zero, map_zero]
  apply isApolar_of_deg_d (isHomogeneousIdeal_kerGradedEval _) hF_hom
  intro h hh hmem
  have hev0 : evalA K (fModuli d L w r) h = 0 := by
    have h0 := (mem_kerGradedEval_iff _ h).mp hmem d
    rwa [MvPolynomial.homogeneousComponent_of_mem hh, ite_eq_left rfl] at h0
  have hsum_eq : MvPolynomial.constantCoeff (apolarAct h F_r) = Λ (evalA K (fModuli d L w r) h) := by
    conv_lhs => rw [h.as_sum, apolarAct_sum_left, map_sum]
    conv_rhs => rw [h.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    have hαdeg : Finsupp.weight (1 : VarIdx k m → ℕ) α = d := hh (MvPolynomial.mem_support_iff.mp hα)
    rw [apolarAct_monomial_left, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.constantCoeff_C,
        hkey_mon α hαdeg]
    have hsmul : MvPolynomial.monomial α (h.coeff α) = h.coeff α • MvPolynomial.monomial α (1 : K) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsmul, map_smul, map_smul, smul_eq_mul]
  rw [hsum_eq, hev0, map_zero]

/-- Lemma 2.1: Saturation, apolarity, exact Hilbert function, and regularity of `Z`. -/
theorem proof_lem_2_1_natural_Z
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
    schemeReg (naturalIdealZ (m := m) L) = max 2 (k - 1) := by
  let i₀ : Fin m := ⟨0, hm⟩
  have : Nonempty (Fin m) := ⟨i₀⟩
  have hZr_eq : ∀ r : Fin k,
      naturalIdealZr (m := m) (L r) r = kerGradedEval K (fNaturalZr (m := m) (L r) r) :=
    fun r => naturalIdealZr_eq_kerGradedEval hm (hL.1 r) r
  have hZr_sat : ∀ r : Fin k, IsSaturated (naturalIdealZr (m := m) (L r) r) := by
    intro r
    rw [hZr_eq r]
    let a := pickNzCoord (hL.1 r)
    exact isSaturated_kerGradedEval (fNaturalZr (m := m) (L r) r) (a₀ := Sum.inl a.1)
      ((gorAlg_isUnit_iff _).mpr a.2)
  have hZr_hom : ∀ r : Fin k, IsHomogeneousIdeal (naturalIdealZr (m := m) (L r) r) := by
    intro r; rw [hZr_eq r]; exact isHomogeneousIdeal_kerGradedEval _
  have hpart1 : ∀ r : Fin k,
      IsLocalSchemeAt (naturalIdealZr (m := m) (L r) r) (pointVec (L r)) ∧
      schemeLen (naturalIdealZr (m := m) (L r) r) = m + 2 ∧
      IsLocalGorenstein1m1 (naturalIdealZr (m := m) (L r) r) (pointVec (L r)) m := by
    intro r
    have hHF_Zr : ∀ j, 2 ≤ j → hilbertFn (naturalIdealZr (m := m) (L r) r) j = m + 2 := by
      intro j hj
      have heq_inf : naturalIdealZr (m := m) (L r) r =
          ⨅ _ : Unit, kerGradedEval K (fNaturalZr (m := m) (L r) r) := by
        rw [iInf_unique, hZr_eq r]
      rw [heq_inf, hilbertFn_iInf_kerGradedEval]
      set Φ : MvPolynomial.homogeneousSubmodule (VarIdx k m) K j →ₗ[K] (Unit → GorAlg K (Fin m)) :=
        LinearMap.pi fun _ : Unit =>
          (evalA K (fNaturalZr (m := m) (L r) r)).toLinearMap.comp
            (MvPolynomial.homogeneousSubmodule (VarIdx k m) K j).subtype
      have hsurj : Function.Surjective Φ := by
        intro g
        set x := g ()
        let N := dualNr (k := k) (m := m) (hL.1 r)
        let h : MvPolynomial (VarIdx k m) K :=
          MvPolynomial.C x.c0 * N ^ j +
          (∑ i : Fin m, MvPolynomial.C (x.c1 i) * N ^ (j - 1) * MvPolynomial.X (Sum.inr (r, i))) +
          MvPolynomial.C x.c2 * N ^ (j - 2) * MvPolynomial.X (Sum.inr (r, i₀)) ^ 2
        have hh : h ∈ MvPolynomial.homogeneousSubmodule (VarIdx k m) K j := by
          have h0 : (MvPolynomial.C x.c0 * N ^ j).IsHomogeneous j := by
            simpa using (MvPolynomial.isHomogeneous_C (VarIdx k m) x.c0).mul
              ((dualNr_isHomogeneous (hL.1 r)).pow j)
          refine (h0.add ?_).add ?_
          · apply MvPolynomial.IsHomogeneous.sum; intro i _
            have h1 := ((MvPolynomial.isHomogeneous_C (VarIdx k m) (x.c1 i)).mul
              ((dualNr_isHomogeneous (hL.1 r)).pow (j - 1))).mul (MvPolynomial.isHomogeneous_X K (Sum.inr (r, i)))
            have : 0 + 1 * (j - 1) + 1 = j := by omega
            rwa [this] at h1
          · have h1 := ((MvPolynomial.isHomogeneous_C (VarIdx k m) x.c2).mul
              ((dualNr_isHomogeneous (hL.1 r)).pow (j - 2))).mul ((MvPolynomial.isHomogeneous_X K (Sum.inr (r, i₀))).pow 2)
            have : 0 + 1 * (j - 2) + 1 * 2 = j := by omega
            rwa [this] at h1
        refine ⟨⟨h, hh⟩, funext fun u => ?_⟩
        cases u
        have hN1 : evalA K (fNaturalZr (m := m) (L r) r) N = 1 := evalA_fNaturalZr_dualNr (hL.1 r) r
        have hX1 : ∀ i : Fin m, evalA K (fNaturalZr (m := m) (L r) r) (MvPolynomial.X (Sum.inr (r, i))) =
            ⟨0, Pi.single i (1 : K), 0⟩ := fun i => by simp [evalA, fNaturalZr]
        have hX2 : evalA K (fNaturalZr (m := m) (L r) r) (MvPolynomial.X (Sum.inr (r, i₀)) ^ 2) = ⟨0, 0, 1⟩ := by
          rw [map_pow, hX1 i₀, sq]
          apply GorAlg.ext (by rw [GorAlg.mul_c0]; ring)
            (funext fun t => by rw [GorAlg.mul_c1]; simp)
          rw [GorAlg.mul_c2]; simp [sum_single_mul_single]
        change evalA K (fNaturalZr (m := m) (L r) r) h = x
        simp only [h, map_add, map_mul, map_pow, map_sum, hN1, one_pow, mul_one, hX1, hX2]
        simp only [evalA, MvPolynomial.aeval_C]
        apply GorAlg.ext
        · rw [GorAlg.add_c0, GorAlg.add_c0, GorAlg.sum_c0, GorAlg.mul_c0, GorAlg.algMap_c0]
          have h0 : ∑ i : Fin m, (algebraMap K (GorAlg K (Fin m)) (x.c1 i) *
              ⟨0, Pi.single i (1 : K), 0⟩).c0 = 0 :=
            Finset.sum_eq_zero fun i _ => by rw [GorAlg.mul_c0]; simp
          rw [h0]; simp
        · funext t
          rw [GorAlg.add_c1, GorAlg.add_c1, GorAlg.sum_c1, GorAlg.mul_c1,
              GorAlg.algMap_c1, GorAlg.algMap_c0, Finset.sum_eq_single t]
          · rw [GorAlg.mul_c1, GorAlg.algMap_c0]; simp
          · intro i _ hne
            rw [GorAlg.mul_c1, GorAlg.algMap_c0]; simp [Pi.single_eq_of_ne (Ne.symm hne)]
          · intro habs; exact absurd (Finset.mem_univ t) habs
        · rw [GorAlg.add_c2, GorAlg.add_c2, GorAlg.sum_c2, GorAlg.mul_c2,
              GorAlg.algMap_c2, GorAlg.algMap_c0]
          have h0 : ∑ i : Fin m, (algebraMap K (GorAlg K (Fin m)) (x.c1 i) *
              ⟨0, Pi.single i (1 : K), 0⟩).c2 = 0 :=
            Finset.sum_eq_zero fun i _ => by rw [GorAlg.mul_c2, GorAlg.algMap_c2]; simp [GorAlg.algMap_c1]
          rw [h0]; simp [GorAlg.algMap_c1]
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top,
          (LinearEquiv.funUnique Unit K (GorAlg K (Fin m))).finrank_eq, gorAlg_finrank, Fintype.card_fin]
    have ⟨hzd, hlen⟩ := isZeroDimScheme_and_len (hZr_hom r) (hZr_sat r) (by omega) hHF_Zr
    have hsupp : ∀ w : VarIdx k m → K, InSupport (naturalIdealZr (m := m) (L r) r) w ↔
        ∃ c : K, c ≠ 0 ∧ w = c • pointVec (L r) := by
      intro w
      constructor
      · rintro ⟨hwne, hweval⟩
        have hU0 : ∀ p : Fin k × Fin m, w (Sum.inr p) = 0 := by
          rintro ⟨s, j⟩
          by_cases hs : s = r
          · subst hs
            have h3 : MvPolynomial.X (Sum.inr (s, j)) ^ 3 ∈ naturalIdealZr (m := m) (L s) s :=
              Ideal.subset_span (Or.inr ⟨j, rfl⟩)
            have := hweval _ h3
            simp at this
            exact this
          · have h1 : MvPolynomial.X (Sum.inr (s, j)) ∈ naturalIdealZr (m := m) (L r) r :=
              Ideal.subset_span (Or.inl (Or.inl (Or.inl (Or.inr ⟨s, j, hs, rfl⟩))))
            simpa using hweval _ h1
        have hmu : MvPolynomial.eval w (dualMu (L r)) = 0 :=
          hweval _ (Ideal.subset_span (Or.inl (Or.inl (Or.inl (Or.inl rfl)))))
        simp only [dualMu, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at hmu
        set a := pickNzCoord (hL.1 r)
        rcases a with ⟨av, ha⟩
        refine ⟨w (Sum.inl av) / L r av, ?_, ?_⟩
        · intro hc0
          apply hwne
          funext v; cases v with
          | inr p => exact hU0 p
          | inl i =>
            have hwa : w (Sum.inl av) = 0 := (div_eq_zero_iff.mp hc0).resolve_right ha
            fin_cases av <;> fin_cases i <;> dsimp at hwa ha
            · exact hwa
            · have hmul0 : L r 0 * w (Sum.inl 1) = 0 := by linear_combination -hmu + L r 1 * hwa
              exact (mul_eq_zero.mp hmul0).resolve_left ha
            · have hmul0 : L r 1 * w (Sum.inl 0) = 0 := by linear_combination hmu + L r 0 * hwa
              exact (mul_eq_zero.mp hmul0).resolve_left ha
            · exact hwa
        · funext v; cases v with
          | inr p => simp [pointVec, hU0 p]
          | inl i =>
            simp only [Pi.smul_apply, smul_eq_mul, pointVec, Sum.elim_inl]
            fin_cases av <;> fin_cases i <;> dsimp at ha ⊢
            · exact (div_mul_cancel₀ _ ha).symm
            · field_simp [ha]; linear_combination -hmu
            · field_simp [ha]; linear_combination hmu
            · exact (div_mul_cancel₀ _ ha).symm
      · rintro ⟨c, hcne, rfl⟩
        refine ⟨fun h0 => ?_, fun h hh => ?_⟩
        · apply hL.1 r
          funext i
          have hi := congrArg (fun f : VarIdx k m → K => f (Sum.inl i)) h0
          simp only [Pi.smul_apply, smul_eq_mul, pointVec, Sum.elim_inl, Pi.zero_apply] at hi
          exact (mul_eq_zero.mp hi).resolve_left hcne
        · rw [hZr_eq r, kerGradedEval, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hh
          have heval_eq : MvPolynomial.eval (c • pointVec (L r)) h =
              ((gradedEval K (fNaturalZr (m := m) (L r) r) h).eval ⟨c, 0, 0⟩).c0 := by
            let evC0 : Polynomial (GorAlg K (Fin m)) →ₐ[K] K :=
              { toFun := fun p => (p.eval ⟨c, 0, 0⟩).c0
                map_one' := by simp; rfl
                map_mul' := fun p q => by simp [GorAlg.mul_c0]
                map_zero' := by simp; rfl
                map_add' := fun p q => by simp [GorAlg.add_c0]
                commutes' := fun k => by simp [GorAlg.algMap_c0] }
            change (MvPolynomial.aeval (c • pointVec (L r))) h =
              (evC0.comp (gradedEval K (fNaturalZr (m := m) (L r) r))) h
            congr 1
            ext v
            cases v with
            | inl i =>
              simp only [MvPolynomial.aeval_X, AlgHom.comp_apply, gradedEval, fNaturalZr,
                evC0, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
                pointVec, Pi.smul_apply, smul_eq_mul, Sum.elim_inl, Polynomial.eval_mul,
                Polynomial.eval_C, Polynomial.eval_X, GorAlg.mul_c0]
              ring
            | inr p =>
              rcases p with ⟨s, j⟩
              simp only [MvPolynomial.aeval_X, AlgHom.comp_apply, gradedEval, fNaturalZr,
                evC0, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
                pointVec, Pi.smul_apply, smul_eq_mul, Sum.elim_inr, mul_zero,
                Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, GorAlg.mul_c0]
              split_ifs <;> simp [GorAlg.zero_c0]
          rw [heval_eq, hh, Polynomial.eval_zero, GorAlg.zero_c0]
    have hgor : IsLocalGorenstein1m1 (naturalIdealZr (m := m) (L r) r) (pointVec (L r)) m := by
      apply isLocalGorenstein1m1_of_algEquiv hm
      intro y₀ hy₀ heval
      let a₀ : K := y₀.coeff (Finsupp.single (Sum.inl 0) 1)
      let a₁ : K := y₀.coeff (Finsupp.single (Sum.inl 1) 1)
      let ubar : GorAlg K (Fin m) := ⟨0, fun i => y₀.coeff (Finsupp.single (Sum.inr (r, i)) 1), 0⟩
      let φ : MvPolynomial (VarIdx k m) K →ₐ[K] GorAlg K (Fin m) :=
        MvPolynomial.aeval fun v => match v with
          | Sum.inl i => L r i • (1 - ubar)
          | Sum.inr (s, j) => if s = r then ⟨0, Pi.single j (1 : K), 0⟩ else 0
      have hy₀_sum : y₀ = ∑ v : VarIdx k m,
          MvPolynomial.C (y₀.coeff (Finsupp.single v 1)) * MvPolynomial.X v := by
        ext α
        rw [MvPolynomial.coeff_sum]
        by_cases hα : Finsupp.weight (1 : VarIdx k m → ℕ) α = 1
        · have hex : ∃ v : VarIdx k m, α = Finsupp.single v 1 := by
            have hsum1 : ∑ w : VarIdx k m, α w = 1 := by
              rwa [weight1_eq_fintype_sum] at hα
            have hne : ∃ v, α v ≠ 0 := by
              by_contra hall; push Not at hall
              have : ∑ w : VarIdx k m, α w = 0 := Finset.sum_eq_zero fun v _ => hall v
              omega
            obtain ⟨v, hv⟩ := hne
            have hv1 : α v = 1 := by
              have hle := (Finset.single_le_sum (f := fun w => α w)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)).trans_eq hsum1
              omega
            refine ⟨v, ?_⟩
            ext w
            by_cases hw : w = v
            · subst hw; simp [hv1]
            · rw [Finsupp.single_eq_of_ne hw]
              have h2 := Finset.add_sum_erase Finset.univ (fun t => α t) (Finset.mem_univ v)
              have hz : ∑ t ∈ Finset.univ.erase v, α t = 0 := by omega
              exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun t => α t)
                (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩)).trans_eq hz)
          obtain ⟨v, rfl⟩ := hex
          rw [Finset.sum_eq_single v]
          · simp [MvPolynomial.X, MvPolynomial.C_mul_monomial]
          · intro w _ hne
            simp [MvPolynomial.X, MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial,
              Finsupp.single_eq_single_iff, hne]
          · intro habs; exact absurd (Finset.mem_univ v) habs
        · have hc0 : y₀.coeff α = 0 := by
            by_contra hne; exact hα (hy₀ hne)
          rw [hc0]
          symm
          apply Finset.sum_eq_zero; intro v _
          rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial, ite_eq_right]
          intro heq; subst heq; simp [weight1_eq_sum] at hα
      have ha_sum : a₀ * L r 0 + a₁ * L r 1 = 1 := by
        have h := heval
        conv_lhs at h => rw [hy₀_sum]
        rw [map_sum, Fintype.sum_sum_type, Fin.sum_univ_two] at h
        have h0 : ∑ p : Fin k × Fin m, MvPolynomial.eval (pointVec (L r))
            (MvPolynomial.C (y₀.coeff (Finsupp.single (Sum.inr p) 1)) * MvPolynomial.X (Sum.inr p)) = 0 :=
          Finset.sum_eq_zero fun p _ => by simp [pointVec]
        rw [h0, add_zero] at h
        simpa [a₀, a₁, pointVec] using h
      have hφ_y0 : φ y₀ = 1 := by
        conv_lhs => rw [hy₀_sum]
        rw [map_sum, Fintype.sum_sum_type, Fin.sum_univ_two]
        have hP : φ (MvPolynomial.C a₀ * MvPolynomial.X (Sum.inl 0)) +
            φ (MvPolynomial.C a₁ * MvPolynomial.X (Sum.inl 1)) = 1 - ubar := by
          simp only [φ, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
            Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul, ← add_smul]
          rw [ha_sum, one_smul]
        have hU : ∑ p : Fin k × Fin m, φ (MvPolynomial.C (y₀.coeff (Finsupp.single (Sum.inr p) 1)) *
            MvPolynomial.X (Sum.inr p)) = ubar := by
          rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
          · apply GorAlg.ext
            · rw [GorAlg.sum_c0]; exact Finset.sum_eq_zero fun i _ => by
                rw [map_mul, GorAlg.mul_c0]; simp [φ]
            · funext t
              rw [GorAlg.sum_c1, Finset.sum_eq_single t]
              · rw [map_mul, GorAlg.mul_c1]; simp [φ, ubar, GorAlg.algMap_c0]
              · intro i _ hne
                rw [map_mul, GorAlg.mul_c1]; simp [φ, GorAlg.algMap_c0, Pi.single_eq_of_ne (Ne.symm hne)]
              · intro habs; exact absurd (Finset.mem_univ t) habs
            · rw [GorAlg.sum_c2]; exact Finset.sum_eq_zero fun i _ => by
                rw [map_mul, GorAlg.mul_c2]; simp [φ, GorAlg.algMap_c2, GorAlg.algMap_c1]
          · intro s _ hne; exact Finset.sum_eq_zero fun i _ => by simp [φ, hne]
          · intro habs; exact absurd (Finset.mem_univ r) habs
        rw [hP, hU, sub_add_cancel]
      have hφ_eval_nf : ∀ (c0 : K) (c1 : Fin m → K) (c2 : K),
          φ (MvPolynomial.C c0 +
            (∑ i : Fin m, MvPolynomial.C (c1 i) * MvPolynomial.X (Sum.inr (r, i))) +
            MvPolynomial.C c2 * MvPolynomial.X (Sum.inr (r, i₀)) ^ 2) = ⟨c0, c1, c2⟩ := by
        intro c0 c1 c2
        have hX2 : φ (MvPolynomial.X (Sum.inr (r, i₀)) ^ 2) = ⟨0, 0, 1⟩ := by
          rw [map_pow]; simp only [φ, MvPolynomial.aeval_X, ↓reduceIte, sq]
          apply GorAlg.ext (by rw [GorAlg.mul_c0]; ring)
            (funext fun t => by rw [GorAlg.mul_c1]; simp)
          rw [GorAlg.mul_c2]; simp [sum_single_mul_single]
        rw [map_add, map_add, map_sum, map_mul, hX2]
        apply GorAlg.ext
        · rw [GorAlg.add_c0, GorAlg.add_c0, GorAlg.sum_c0, GorAlg.mul_c0]
          have h0 : ∑ i : Fin m, (φ (MvPolynomial.C (c1 i) * MvPolynomial.X (Sum.inr (r, i)))).c0 = 0 :=
            Finset.sum_eq_zero fun i _ => by rw [map_mul, GorAlg.mul_c0]; simp [φ]
          rw [h0]; simp [φ, GorAlg.algMap_c0]
        · funext t
          rw [GorAlg.add_c1, GorAlg.add_c1, GorAlg.sum_c1, GorAlg.mul_c1, Finset.sum_eq_single t]
          · rw [map_mul, GorAlg.mul_c1]; simp [φ, GorAlg.algMap_c0, GorAlg.algMap_c1]
          · intro i _ hne
            rw [map_mul, GorAlg.mul_c1]; simp [φ, GorAlg.algMap_c0, Pi.single_eq_of_ne (Ne.symm hne)]
          · intro habs; exact absurd (Finset.mem_univ t) habs
        · rw [GorAlg.add_c2, GorAlg.add_c2, GorAlg.sum_c2, GorAlg.mul_c2]
          have h0 : ∑ i : Fin m, (φ (MvPolynomial.C (c1 i) * MvPolynomial.X (Sum.inr (r, i)))).c2 = 0 :=
            Finset.sum_eq_zero fun i _ => by
              rw [map_mul, GorAlg.mul_c2]; simp [φ, GorAlg.algMap_c2, GorAlg.algMap_c1]
          rw [h0]; simp [φ, GorAlg.algMap_c2, GorAlg.algMap_c0, GorAlg.algMap_c1]
      have hφ_surj : Function.Surjective φ := fun x =>
        ⟨MvPolynomial.C x.c0 +
          (∑ i : Fin m, MvPolynomial.C (x.c1 i) * MvPolynomial.X (Sum.inr (r, i))) +
          MvPolynomial.C x.c2 * MvPolynomial.X (Sum.inr (r, i₀)) ^ 2, hφ_eval_nf x.c0 x.c1 x.c2⟩
      have hK_le_ker : naturalIdealZr (m := m) (L r) r ⊔ Ideal.span {y₀ - 1} ≤ RingHom.ker φ.toRingHom := by
        refine sup_le ?_ ?_
        · unfold naturalIdealZr
          rw [Ideal.span_le]
          intro f hf
          rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          rcases hf with ((((rfl | ⟨s, j, hne, rfl⟩) | ⟨i, j, hne, rfl⟩) | ⟨i, j, rfl⟩) | ⟨i, rfl⟩)
          · simp only [dualMu, φ, map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
              Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul]
            rw [mul_comm (L r 1) (L r 0), sub_self]
          · simp [φ, hne]
          · simp only [φ, map_mul, MvPolynomial.aeval_X, ↓reduceIte]
            apply GorAlg.ext (by rw [GorAlg.mul_c0, GorAlg.zero_c0]; ring)
              (funext fun t => by rw [GorAlg.mul_c1, GorAlg.zero_c1]; simp)
            rw [GorAlg.mul_c2, GorAlg.zero_c2]; simp [sum_single_mul_single, hne]
          · simp only [φ, map_sub, map_pow, MvPolynomial.aeval_X, ↓reduceIte]
            have hsq : ∀ l : Fin m, (⟨0, Pi.single l (1 : K), 0⟩ : GorAlg K (Fin m)) ^ 2 = ⟨0, 0, 1⟩ := fun l => by
              rw [sq]; apply GorAlg.ext (by rw [GorAlg.mul_c0]; ring)
                (funext fun t => by rw [GorAlg.mul_c1]; simp)
              rw [GorAlg.mul_c2]; simp [sum_single_mul_single]
            rw [hsq i, hsq j, sub_self]
          · simp only [φ, map_pow, MvPolynomial.aeval_X, ↓reduceIte]
            rw [pow_succ, sq]
            have hsq : (⟨0, Pi.single i (1 : K), 0⟩ : GorAlg K (Fin m)) * ⟨0, Pi.single i (1 : K), 0⟩ = ⟨0, 0, 1⟩ := by
              apply GorAlg.ext (by rw [GorAlg.mul_c0]; ring)
                (funext fun t => by rw [GorAlg.mul_c1]; simp)
              rw [GorAlg.mul_c2]; simp [sum_single_mul_single]
            rw [hsq]
            exact GorAlg.ext (by rw [GorAlg.mul_c0, GorAlg.zero_c0]; ring)
              (funext fun t => by rw [GorAlg.mul_c1, GorAlg.zero_c1]; simp)
              (by rw [GorAlg.mul_c2, GorAlg.zero_c2]; simp)
        · rw [Ideal.span_le]
          intro f hf
          rw [Set.mem_singleton_iff] at hf; subst hf
          rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              map_sub, hφ_y0, map_one, sub_self]
      have hker_eq : RingHom.ker φ.toRingHom = naturalIdealZr (m := m) (L r) r ⊔ Ideal.span {y₀ - 1} := by
        apply le_antisymm _ hK_le_ker
        set K_id := naturalIdealZr (m := m) (L r) r ⊔ Ideal.span {y₀ - 1}
        have hI_le : naturalIdealZr (m := m) (L r) r ≤ K_id := le_sup_left
        have hy0_mem : y₀ - 1 ∈ K_id := Ideal.mem_sup_right (Ideal.subset_span rfl)
        let N := dualNr (k := k) (m := m) (hL.1 r)
        have hmu_K : dualMu (k := k) (m := m) (L r) ∈ K_id :=
          hI_le (Ideal.subset_span (Or.inl (Or.inl (Or.inl (Or.inl rfl)))))
        have hX_inl_K : ∀ b : Fin 2, MvPolynomial.X (Sum.inl b) - MvPolynomial.C (L r b) * N ∈ K_id :=
          X_inl_sub_dualNr_mem (hL.1 r) hmu_K
        have hN_red : N - (1 - ∑ i : Fin m, MvPolynomial.C (y₀.coeff (Finsupp.single (Sum.inr (r, i)) 1)) *
            MvPolynomial.X (Sum.inr (r, i))) ∈ K_id := by
          let q := Ideal.Quotient.mk K_id
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
          have hq0 : q (MvPolynomial.X (Sum.inl 0)) = q (MvPolynomial.C (L r 0) * N) := by
            rw [← sub_eq_zero, ← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (hX_inl_K 0)
          have hq1 : q (MvPolynomial.X (Sum.inl 1)) = q (MvPolynomial.C (L r 1) * N) := by
            rw [← sub_eq_zero, ← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (hX_inl_K 1)
          have hq_other : ∀ s ≠ r, ∀ j : Fin m, q (MvPolynomial.X (Sum.inr (s, j))) = 0 :=
            fun s hs j => Ideal.Quotient.eq_zero_iff_mem.mpr
              (hI_le (Ideal.subset_span (Or.inl (Or.inl (Or.inl (Or.inr ⟨s, j, hs, rfl⟩))))))
          have hqy0 : q y₀ = 1 := by
            rw [← sub_eq_zero, ← map_one q, ← map_sub]
            exact Ideal.Quotient.eq_zero_iff_mem.mpr hy0_mem
          have hqy0' : q y₀ = q N + q (∑ i : Fin m,
              MvPolynomial.C (y₀.coeff (Finsupp.single (Sum.inr (r, i)) 1)) * MvPolynomial.X (Sum.inr (r, i))) := by
            conv_lhs => rw [hy₀_sum]
            rw [map_sum, Fintype.sum_sum_type, Fin.sum_univ_two, map_mul, map_mul, hq0, hq1]
            have hP : q (MvPolynomial.C a₀) * q (MvPolynomial.C (L r 0) * N) +
                q (MvPolynomial.C a₁) * q (MvPolynomial.C (L r 1) * N) = q N := by
              rw [← map_mul, ← map_mul, ← map_add]
              have : MvPolynomial.C a₀ * (MvPolynomial.C (L r 0) * N) +
                  MvPolynomial.C a₁ * (MvPolynomial.C (L r 1) * N) =
                  MvPolynomial.C (a₀ * L r 0 + a₁ * L r 1) * N := by
                rw [map_add, map_mul, map_mul]; ring
              rw [this, ha_sum, map_one, one_mul]
            have hU : ∑ p : Fin k × Fin m,
                q (MvPolynomial.C (y₀.coeff (Finsupp.single (Sum.inr p) 1)) * MvPolynomial.X (Sum.inr p)) =
                q (∑ i : Fin m, MvPolynomial.C (y₀.coeff (Finsupp.single (Sum.inr (r, i)) 1)) *
                  MvPolynomial.X (Sum.inr (r, i))) := by
              rw [Fintype.sum_prod_type, map_sum]
              exact Finset.sum_eq_single r
                (fun s _ hne => Finset.sum_eq_zero fun j _ => by rw [map_mul, hq_other s hne j, mul_zero])
                (fun habs => absurd (Finset.mem_univ r) habs)
            change q (MvPolynomial.C a₀) * q (MvPolynomial.C (L r 0) * N) +
                q (MvPolynomial.C a₁) * q (MvPolynomial.C (L r 1) * N) + _ = _
            rw [hP, hU]
          rw [map_sub, map_one]
          linear_combination hqy0 - hqy0'
        intro h hh
        have hsub : ∀ p : MvPolynomial (VarIdx k m) K,
            ∃ (c0 : K) (c1 : Fin m → K) (c2 : K),
              p - (MvPolynomial.C c0 +
                (∑ i : Fin m, MvPolynomial.C (c1 i) * MvPolynomial.X (Sum.inr (r, i))) +
                MvPolynomial.C c2 * MvPolynomial.X (Sum.inr (r, i₀)) ^ 2) ∈ K_id := by
          let S : Submodule K (MvPolynomial (VarIdx k m) K ⧸ K_id) :=
            Submodule.span K (
              {Ideal.Quotient.mk K_id 1} ∪
              Set.range (fun i : Fin m => Ideal.Quotient.mk K_id (MvPolynomial.X (Sum.inr (r, i)))) ∪
              {Ideal.Quotient.mk K_id (MvPolynomial.X (Sum.inr (r, i₀)) ^ 2)})
          have hS_mul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S := by
            intro x hx y hy
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
            · intro a ha
              refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
              · intro b hb
                have hq_mul_ne : ∀ i₁ i₂ : Fin m, i₁ ≠ i₂ →
                    Ideal.Quotient.mk K_id (MvPolynomial.X (Sum.inr (r, i₁))) *
                      Ideal.Quotient.mk K_id (MvPolynomial.X (Sum.inr (r, i₂))) = 0 := by
                  intro i₁ i₂ hne
                  rw [← map_mul]
                  exact Ideal.Quotient.eq_zero_iff_mem.mpr
                    (hI_le (Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨i₁, i₂, hne, rfl⟩)))))
                have hq_sq : ∀ i : Fin m,
                    Ideal.Quotient.mk K_id (MvPolynomial.X (Sum.inr (r, i))) *
                      Ideal.Quotient.mk K_id (MvPolynomial.X (Sum.inr (r, i))) =
                    Ideal.Quotient.mk K_id (MvPolynomial.X (Sum.inr (r, i₀)) ^ 2) := by
                  intro i
                  rw [← map_mul, ← sq, ← sub_eq_zero, ← map_sub]
                  exact Ideal.Quotient.eq_zero_iff_mem.mpr
                    (hI_le (Ideal.subset_span (Or.inl (Or.inr ⟨i, i₀, rfl⟩))))
                have hq_cube : ∀ i : Fin m,
                    Ideal.Quotient.mk K_id (MvPolynomial.X (Sum.inr (r, i))) *
                      Ideal.Quotient.mk K_id (MvPolynomial.X (Sum.inr (r, i₀)) ^ 2) = 0 := by
                  intro i
                  by_cases hi : i = i₀
                  · subst hi
                    rw [← map_mul, ← pow_succ']
                    exact Ideal.Quotient.eq_zero_iff_mem.mpr
                      (hI_le (Ideal.subset_span (Or.inr ⟨i₀, rfl⟩)))
                  · rw [sq, map_mul, ← mul_assoc, hq_mul_ne i i₀ hi, zero_mul]
                rcases ha with (rfl | ⟨i, rfl⟩) | rfl <;> rcases hb with (rfl | ⟨j, rfl⟩) | rfl
                · rw [map_one, one_mul]; exact Submodule.subset_span (Or.inl (Or.inl rfl))
                · rw [map_one, one_mul]; exact Submodule.subset_span (Or.inl (Or.inr ⟨j, rfl⟩))
                · rw [map_one, one_mul]; exact Submodule.subset_span (Or.inr rfl)
                · rw [map_one, mul_one]; exact Submodule.subset_span (Or.inl (Or.inr ⟨i, rfl⟩))
                · by_cases hij : i = j
                  · subst hij; rw [hq_sq i]; exact Submodule.subset_span (Or.inr rfl)
                  · rw [hq_mul_ne i j hij]; exact S.zero_mem
                · rw [hq_cube i]; exact S.zero_mem
                · rw [map_one, mul_one]; exact Submodule.subset_span (Or.inr rfl)
                · rw [mul_comm, hq_cube j]; exact S.zero_mem
                · have hsq2 : Ideal.Quotient.mk K_id (MvPolynomial.X (Sum.inr (r, i₀)) ^ 2) *
                      Ideal.Quotient.mk K_id (MvPolynomial.X (Sum.inr (r, i₀)) ^ 2) = 0 := by
                    have h3 : Ideal.Quotient.mk K_id (MvPolynomial.X (Sum.inr (r, i₀)) ^ 3) = 0 :=
                      Ideal.Quotient.eq_zero_iff_mem.mpr (hI_le (Ideal.subset_span (Or.inr ⟨i₀, rfl⟩)))
                    rw [← map_mul]
                    have hpow4 : (MvPolynomial.X (Sum.inr (r, i₀)) ^ 2 : MvPolynomial (VarIdx k m) K) *
                        MvPolynomial.X (Sum.inr (r, i₀)) ^ 2 =
                        MvPolynomial.X (Sum.inr (r, i₀)) * MvPolynomial.X (Sum.inr (r, i₀)) ^ 3 := by ring
                    rw [hpow4, map_mul, h3, mul_zero]
                  rw [hsq2]; exact S.zero_mem
              · rw [mul_zero]; exact S.zero_mem
              · intro b₁ b₂ _ _ ih1 ih2; rw [mul_add]; exact S.add_mem ih1 ih2
              · intro c b _ ih; rw [mul_smul_comm]; exact S.smul_mem c ih
            · rw [zero_mul]; exact S.zero_mem
            · intro a₁ a₂ _ _ ih1 ih2; rw [add_mul]; exact S.add_mem ih1 ih2
            · intro c a _ ih; rw [smul_mul_assoc]; exact S.smul_mem c ih
          have hS_top : ∀ p : MvPolynomial (VarIdx k m) K, Ideal.Quotient.mk K_id p ∈ S := by
            intro p
            induction p using MvPolynomial.induction_on with
            | C c =>
              have : Ideal.Quotient.mk K_id (MvPolynomial.C c) = c • Ideal.Quotient.mk K_id 1 := by
                rw [MvPolynomial.C_eq_smul_one]
                exact map_smul (Ideal.Quotient.mkₐ K K_id) c 1
              rw [this]; exact S.smul_mem c (Submodule.subset_span (Or.inl (Or.inl rfl)))
            | add p₁ p₂ ih1 ih2 => rw [map_add]; exact S.add_mem ih1 ih2
            | mul_X p v ih =>
              rw [map_mul]
              apply hS_mul _ ih
              cases v with
              | inr q =>
                rcases q with ⟨s, j⟩
                by_cases hs : s = r
                · subst hs; exact Submodule.subset_span (Or.inl (Or.inr ⟨j, rfl⟩))
                · have h0 : Ideal.Quotient.mk K_id (MvPolynomial.X (Sum.inr (s, j))) = 0 :=
                    Ideal.Quotient.eq_zero_iff_mem.mpr
                      (hI_le (Ideal.subset_span (Or.inl (Or.inl (Or.inl (Or.inr ⟨s, j, hs, rfl⟩))))))
                  rw [h0]; exact S.zero_mem
              | inl b =>
                have hN_S : Ideal.Quotient.mk K_id N ∈ S := by
                  have hqN : Ideal.Quotient.mk K_id N =
                      Ideal.Quotient.mk K_id 1 - ∑ i : Fin m,
                        (y₀.coeff (Finsupp.single (Sum.inr (r, i)) 1)) •
                          Ideal.Quotient.mk K_id (MvPolynomial.X (Sum.inr (r, i))) := by
                    have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hN_red
                    rw [map_sub, map_sub, map_sum, sub_eq_zero] at h0
                    rw [h0]
                    congr 1
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [← MvPolynomial.smul_eq_C_mul]; rfl
                  rw [hqN]
                  exact S.sub_mem (Submodule.subset_span (Or.inl (Or.inl rfl)))
                    (S.sum_mem fun i _ => S.smul_mem _ (Submodule.subset_span (Or.inl (Or.inr ⟨i, rfl⟩))))
                have hXb : Ideal.Quotient.mk K_id (MvPolynomial.X (Sum.inl b)) =
                    L r b • Ideal.Quotient.mk K_id N := by
                  have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hX_inl_K b)
                  rw [map_sub, sub_eq_zero, ← MvPolynomial.smul_eq_C_mul] at h0
                  exact h0
                rw [hXb]
                exact S.smul_mem _ hN_S
          intro p
          have hpS := hS_top p
          dsimp only [S] at hpS
          rw [Submodule.span_union, Submodule.span_union, Submodule.mem_sup] at hpS
          rcases hpS with ⟨x01, hx01, x2, hx2, hsum⟩
          rw [Submodule.mem_sup] at hx01
          rcases hx01 with ⟨x0, hx0, x1, hx1, rfl⟩
          rw [Submodule.mem_span_singleton] at hx0 hx2
          obtain ⟨c0, rfl⟩ := hx0
          obtain ⟨c2, rfl⟩ := hx2
          rw [Submodule.mem_span_range_iff_exists_fun] at hx1
          obtain ⟨c1, rfl⟩ := hx1
          refine ⟨c0, c1, c2, ?_⟩
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, ← hsum,
              map_add, map_add, map_sum]
          congr 1
          · congr 1
            · rw [MvPolynomial.C_eq_smul_one]
              exact (map_smul (Ideal.Quotient.mkₐ K K_id) c0 1).symm
            · refine Finset.sum_congr rfl fun i _ => ?_
              rw [← MvPolynomial.smul_eq_C_mul]; rfl
          · rw [← MvPolynomial.smul_eq_C_mul]; rfl
        obtain ⟨c0, c1, c2, hdiff⟩ := hsub h
        have h0 : φ (MvPolynomial.C c0 +
            (∑ i : Fin m, MvPolynomial.C (c1 i) * MvPolynomial.X (Sum.inr (r, i))) +
            MvPolynomial.C c2 * MvPolynomial.X (Sum.inr (r, i₀)) ^ 2) = 0 := by
          have hd0 : φ (h - (MvPolynomial.C c0 +
              (∑ i : Fin m, MvPolynomial.C (c1 i) * MvPolynomial.X (Sum.inr (r, i))) +
              MvPolynomial.C c2 * MvPolynomial.X (Sum.inr (r, i₀)) ^ 2)) = 0 := hK_le_ker hdiff
          have hφh : φ h = 0 := RingHom.mem_ker.mp hh
          rw [map_sub, hφh, zero_sub, neg_eq_zero] at hd0
          exact hd0
        rw [hφ_eval_nf] at h0
        have hc0 : c0 = 0 := congrArg GorAlg.c0 h0
        have hc1 : c1 = 0 := congrArg GorAlg.c1 h0
        have hc2 : c2 = 0 := congrArg GorAlg.c2 h0
        simp only [hc0, hc1, hc2, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero,
          add_zero, sub_zero] at hdiff
        exact hdiff
      exact ⟨(Ideal.quotientEquivAlgOfEq K hker_eq.symm).trans
        (Ideal.quotientKerAlgEquivOfSurjective hφ_surj)⟩
    exact ⟨⟨hzd, hsupp⟩, hlen, hgor⟩
  have hZ_eq : naturalIdealZ (m := m) L =
      ⨅ r : Fin k, kerGradedEval K (fNaturalZr (m := m) (L r) r) := by
    unfold naturalIdealZ
    exact iInf_congr hZr_eq
  have hZ_hom : IsHomogeneousIdeal (naturalIdealZ (m := m) L) :=
    isHomogeneousIdeal_iInf _ hZr_hom
  have hZ_sat : IsSaturated (naturalIdealZ (m := m) L) :=
    isSaturated_iInf _ hZr_sat
  have hZ_apolar : IsApolar (naturalIdealZ (m := m) L) (formF (m := m) d L) := by
    rw [hZ_eq, formF]
    apply isApolar_iInf_sum
    intro r
    have h := isApolar_ker_fModuli (m := m) hd L 0 r
    rw [fModuli_zero_eq] at h
    simpa using h
  have hZ_HF : ∀ j : ℕ, hilbertFn (naturalIdealZ (m := m) L) j =
      min k (j + 1) + (if 1 ≤ j then k * m else 0) + (if 2 ≤ j then k else 0) := by
    intro j
    rw [hZ_eq, hilbertFn_iInf_kerGradedEval]
    set Φ : MvPolynomial.homogeneousSubmodule (VarIdx k m) K j →ₗ[K] (Fin k → GorAlg K (Fin m)) :=
      LinearMap.pi fun r : Fin k =>
        (evalA K (fNaturalZr (m := m) (L r) r)).toLinearMap.comp
          (MvPolynomial.homogeneousSubmodule (VarIdx k m) K j).subtype
    let evP : MvPolynomial.homogeneousSubmodule (VarIdx k m) K j →ₗ[K] (Fin k → K) :=
      { toFun := fun h r => MvPolynomial.eval (pointVec (L r)) h.1
        map_add' := fun x y => funext fun r => map_add _ _ _
        map_smul' := fun c x => funext fun r => by simp }
    let eCod : (Fin k → GorAlg K (Fin m)) ≃ₗ[K] (Fin k → K) × (Fin k → Fin m → K) × (Fin k → K) :=
      { toFun := fun g => (fun r => (g r).c0, fun r => (g r).c1, fun r => (g r).c2)
        invFun := fun p r => ⟨p.1 r, p.2.1 r, p.2.2 r⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hrange_eq : (LinearMap.range Φ).map eCod.toLinearMap =
        (LinearMap.range evP).prod
          ((if 1 ≤ j then (⊤ : Submodule K (Fin k → Fin m → K)) else ⊥).prod
            (if 2 ≤ j then (⊤ : Submodule K (Fin k → K)) else ⊥)) := by
      have hc0_eq : ∀ (h : MvPolynomial.homogeneousSubmodule (VarIdx k m) K j) (r : Fin k),
          (Φ h r).c0 = evP h r := by
        intro ⟨h, hh⟩ r
        let proj0 : GorAlg K (Fin m) →ₐ[K] K :=
          { toFun := GorAlg.c0, map_one' := rfl, map_mul' := fun _ _ => rfl,
            map_zero' := rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
        change (proj0.comp (evalA K (fNaturalZr (m := m) (L r) r))) h = MvPolynomial.aeval (pointVec (L r)) h
        congr 1; ext v
        cases v with
        | inl i => simp [proj0, evalA, fNaturalZr, pointVec]
        | inr p => rcases p with ⟨s, i⟩; simp only [AlgHom.comp_apply, evalA, MvPolynomial.aeval_X, fNaturalZr, proj0, pointVec, Sum.elim_inr]; split_ifs <;> rfl
      ext ⟨u0, u1, u2⟩
      simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_prod]
      constructor
      · rintro ⟨_, ⟨⟨h, hh⟩, rfl⟩, heq⟩
        have h0 : u0 = evP ⟨h, hh⟩ := by
          have := congrArg Prod.fst heq
          simpa [eCod, hc0_eq] using this.symm
        have h1 : u1 ∈ if 1 ≤ j then (⊤ : Submodule K (Fin k → Fin m → K)) else ⊥ := by
          split_ifs with hj1
          · trivial
          · have hj0 : j = 0 := by omega
            subst hj0
            have hhc : h = MvPolynomial.C (MvPolynomial.constantCoeff h) := by
              ext α
              by_cases hα : α = 0
              · subst hα; simp [MvPolynomial.constantCoeff_eq]
              · rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hα)]
                by_contra hne
                have hdeg : Finsupp.weight (1 : VarIdx k m → ℕ) α = 0 := hh hne
                rw [weight1_eq_fintype_sum] at hdeg
                apply hα
                ext v
                exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun v => α v)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)).trans_eq hdeg)
            have hu1 : u1 = fun r => (evalA K (fNaturalZr (m := m) (L r) r) h).c1 := by
              have := congrArg (fun p => p.2.1) heq
              exact this.symm
            rw [hu1, hhc]
            exact funext fun r => funext fun i => by simp [evalA, GorAlg.algMap_c1]
        have h2 : u2 ∈ if 2 ≤ j then (⊤ : Submodule K (Fin k → K)) else ⊥ := by
          split_ifs with hj2
          · trivial
          · have hu2 : u2 = fun r => (evalA K (fNaturalZr (m := m) (L r) r) h).c2 := by
              have := congrArg (fun p => p.2.2) heq
              exact this.symm
            rw [hu2]
            funext r
            rw [h.as_sum, map_sum, GorAlg.sum_c2]
            apply Finset.sum_eq_zero; intro α hα
            have hdeg : Finsupp.weight (1 : VarIdx k m → ℕ) α = j := hh (MvPolynomial.mem_support_iff.mp hα)
            have hdeg_le : Finsupp.weight (1 : VarIdx k m → ℕ) α ≤ 1 := by omega
            simp only [evalA, MvPolynomial.aeval_monomial]
            have hle1 : ∑ p : Fin k × Fin m, α (Sum.inr p) ≤ 1 := by
              rw [weight1_eq_fintype_sum, Fintype.sum_sum_type] at hdeg_le
              omega
            by_cases hU0 : ∑ p : Fin k × Fin m, α (Sum.inr p) = 0
            · have hall : ∀ p, α (Sum.inr p) = 0 := fun p =>
                Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun p => α (Sum.inr p))
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)).trans_eq hU0)
              rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type, Fin.prod_univ_two]
              have h1 : ∏ p : Fin k × Fin m, fNaturalZr (m := m) (L r) r (Sum.inr p) ^ α (Sum.inr p) = 1 :=
                Finset.prod_eq_one fun p _ => by rw [hall p, pow_zero]
              rw [h1, mul_one]
              have hpow0 : ∀ (c : K) (n : ℕ), (⟨c, 0, 0⟩ : GorAlg K (Fin m)) ^ n = ⟨c ^ n, 0, 0⟩ := by
                intro c n; induction n with
                | zero => simp [pow_zero]; rfl
                | succ n ih =>
                  rw [pow_succ, ih, pow_succ]
                  exact GorAlg.ext (by rw [GorAlg.mul_c0])
                    (funext fun i => by rw [GorAlg.mul_c1]; simp)
                    (by rw [GorAlg.mul_c2]; simp)
              simp only [fNaturalZr, hpow0]
              rw [GorAlg.mul_c2, GorAlg.mul_c2, GorAlg.algMap_c2]
              simp [GorAlg.algMap_c1, GorAlg.mul_c1]
            · have hU1 : ∑ p : Fin k × Fin m, α (Sum.inr p) = 1 := by omega
              have hex : ∃ p₀, α (Sum.inr p₀) = 1 ∧ ∀ p ≠ p₀, α (Sum.inr p) = 0 := by
                have hne : ∃ p₀, α (Sum.inr p₀) ≠ 0 := by
                  by_contra hall; push Not at hall
                  exact hU0 (Finset.sum_eq_zero fun p _ => hall p)
                obtain ⟨p₀, hp₀⟩ := hne
                have hle := (Finset.single_le_sum (f := fun p => α (Sum.inr p))
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ p₀)).trans_eq hU1
                have hp1 : α (Sum.inr p₀) = 1 := by omega
                refine ⟨p₀, hp1, fun p hne' => ?_⟩
                have h2 := Finset.add_sum_erase Finset.univ (fun p => α (Sum.inr p)) (Finset.mem_univ p₀)
                have hz : ∑ p ∈ Finset.univ.erase p₀, α (Sum.inr p) = 0 := by omega
                exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun p => α (Sum.inr p))
                  (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hne', Finset.mem_univ p⟩)).trans_eq hz)
              obtain ⟨⟨s₀, j₀⟩, hp1, hrest⟩ := hex
              rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type, Fin.prod_univ_two,
                  Finset.prod_eq_single (s₀, j₀) (fun p _ hne => by rw [hrest p hne, pow_zero])
                    (fun habs => absurd (Finset.mem_univ _) habs), hp1, pow_one]
              have hpow0 : ∀ (c : K) (n : ℕ), (⟨c, 0, 0⟩ : GorAlg K (Fin m)) ^ n = ⟨c ^ n, 0, 0⟩ := by
                intro c n; induction n with
                | zero => simp [pow_zero]; rfl
                | succ n ih =>
                  rw [pow_succ, ih, pow_succ]
                  exact GorAlg.ext (by rw [GorAlg.mul_c0])
                    (funext fun i => by rw [GorAlg.mul_c1]; simp)
                    (by rw [GorAlg.mul_c2]; simp)
              simp only [fNaturalZr, hpow0]
              have hP0 : (⟨L r 0 ^ α (Sum.inl 0), 0, 0⟩ : GorAlg K (Fin m)) *
                  ⟨L r 1 ^ α (Sum.inl 1), 0, 0⟩ = ⟨L r 0 ^ α (Sum.inl 0) * L r 1 ^ α (Sum.inl 1), 0, 0⟩ :=
                GorAlg.ext (by rw [GorAlg.mul_c0])
                  (funext fun i => by rw [GorAlg.mul_c1]; simp)
                  (by rw [GorAlg.mul_c2]; simp)
              rw [hP0]
              split_ifs
              · rw [GorAlg.mul_c2, GorAlg.mul_c2, GorAlg.algMap_c2]; simp [GorAlg.algMap_c1, GorAlg.mul_c1]
              · simp [GorAlg.zero_c2]
        exact ⟨⟨⟨h, hh⟩, h0.symm⟩, h1, h2⟩
      · rintro ⟨⟨⟨h0, hh0⟩, rfl⟩, hu1, hu2⟩
        let πP : MvPolynomial (VarIdx k m) K →ₐ[K] MvPolynomial (VarIdx k m) K :=
          MvPolynomial.aeval fun v => match v with
            | Sum.inl i => MvPolynomial.X (Sum.inl i)
            | Sum.inr _ => 0
        have hπP_hom : (πP h0).IsHomogeneous j := by
          rw [h0.as_sum, map_sum]
          apply MvPolynomial.IsHomogeneous.sum; intro α hα
          have hdeg : Finsupp.weight (1 : VarIdx k m → ℕ) α = j := hh0 (MvPolynomial.mem_support_iff.mp hα)
          simp only [πP, MvPolynomial.aeval_monomial]
          by_cases hU : ∃ p, α (Sum.inr p) ≠ 0
          · obtain ⟨p, hp⟩ := hU
            have h0' : Finsupp.prod α (fun v n => (match v with | Sum.inl i => MvPolynomial.X (Sum.inl i) | Sum.inr _ => (0 : MvPolynomial (VarIdx k m) K)) ^ n) = 0 := by
              rw [Finsupp.prod]; apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hp); simp [zero_pow hp]
            rw [h0', mul_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
          · push Not at hU
            rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type, Fin.prod_univ_two]
            have h1 : ∏ p : Fin k × Fin m, (0 : MvPolynomial (VarIdx k m) K) ^ α (Sum.inr p) = 1 :=
              Finset.prod_eq_one fun p _ => by rw [hU p, pow_zero]
            rw [h1, mul_one]
            have hPdeg : α (Sum.inl 0) + α (Sum.inl 1) = j := by
              rw [weight1_eq_fintype_sum, Fintype.sum_sum_type, Fin.sum_univ_two] at hdeg
              have hz : ∑ p : Fin k × Fin m, α (Sum.inr p) = 0 := Finset.sum_eq_zero fun p _ => hU p
              omega
            have hhom := (MvPolynomial.isHomogeneous_C (VarIdx k m) (h0.coeff α)).mul
              (((MvPolynomial.isHomogeneous_X K (Sum.inl 0 : VarIdx k m)).pow (α (Sum.inl 0))).mul
                ((MvPolynomial.isHomogeneous_X K (Sum.inl 1 : VarIdx k m)).pow (α (Sum.inl 1))))
            have : 0 + (1 * α (Sum.inl 0) + 1 * α (Sum.inl 1)) = j := by omega
            rwa [this] at hhom
        have hπP_eval : ∀ r : Fin k, evalA K (fNaturalZr (m := m) (L r) r) (πP h0) =
            ⟨evP ⟨h0, hh0⟩ r, 0, 0⟩ := by
          intro r
          let lift0 : K →ₐ[K] GorAlg K (Fin m) := Algebra.ofId K (GorAlg K (Fin m))
          change ((evalA K (fNaturalZr (m := m) (L r) r)).comp πP) h0 = (lift0.comp (MvPolynomial.aeval (pointVec (L r)))) h0
          congr 1; ext v
          cases v with
          | inl i => simp [πP, evalA, lift0, pointVec]; rfl
          | inr p => simp [πP, evalA, lift0, pointVec]
        let h1 : MvPolynomial (VarIdx k m) K :=
          if 1 ≤ j then ∑ r : Fin k, ∑ i : Fin m,
            MvPolynomial.C (u1 r i) * dualNr (hL.1 r) ^ (j - 1) * MvPolynomial.X (Sum.inr (r, i))
          else 0
        let h2 : MvPolynomial (VarIdx k m) K :=
          if 2 ≤ j then ∑ r : Fin k,
            MvPolynomial.C (u2 r) * dualNr (hL.1 r) ^ (j - 2) * MvPolynomial.X (Sum.inr (r, i₀)) ^ 2
          else 0
        have hh1 : h1.IsHomogeneous j := by
          simp only [h1]; split_ifs with hj1
          · apply MvPolynomial.IsHomogeneous.sum; intro r _
            apply MvPolynomial.IsHomogeneous.sum; intro i _
            have h := ((MvPolynomial.isHomogeneous_C (VarIdx k m) (u1 r i)).mul
              ((dualNr_isHomogeneous (hL.1 r)).pow (j - 1))).mul (MvPolynomial.isHomogeneous_X K (Sum.inr (r, i)))
            have : 0 + 1 * (j - 1) + 1 = j := by omega
            rwa [this] at h
          · exact MvPolynomial.isHomogeneous_zero _ _ _
        have hh2 : h2.IsHomogeneous j := by
          simp only [h2]; split_ifs with hj2
          · apply MvPolynomial.IsHomogeneous.sum; intro r _
            have h := ((MvPolynomial.isHomogeneous_C (VarIdx k m) (u2 r)).mul
              ((dualNr_isHomogeneous (hL.1 r)).pow (j - 2))).mul ((MvPolynomial.isHomogeneous_X K (Sum.inr (r, i₀))).pow 2)
            have : 0 + 1 * (j - 2) + 1 * 2 = j := by omega
            rwa [this] at h
          · exact MvPolynomial.isHomogeneous_zero _ _ _
        refine ⟨Φ ⟨πP h0 + h1 + h2, (hπP_hom.add hh1).add hh2⟩, ⟨⟨πP h0 + h1 + h2, (hπP_hom.add hh1).add hh2⟩, rfl⟩, ?_⟩
        have hev_h1 : ∀ r : Fin k, evalA K (fNaturalZr (m := m) (L r) r) h1 = ⟨0, u1 r, 0⟩ := by
          intro r
          simp only [h1]; split_ifs with hj1
          · rw [map_sum, Finset.sum_eq_single r]
            · rw [map_sum]
              have hN1 := evalA_fNaturalZr_dualNr (m := m) (hL.1 r) r
              apply GorAlg.ext
              · rw [GorAlg.sum_c0]; exact Finset.sum_eq_zero fun i _ => by
                  rw [map_mul, map_mul, map_pow, hN1, one_pow, mul_one, GorAlg.mul_c0]
                  simp [evalA, fNaturalZr]
              · funext t
                rw [GorAlg.sum_c1, Finset.sum_eq_single t]
                · rw [map_mul, map_mul, map_pow, hN1, one_pow, mul_one, GorAlg.mul_c1]
                  simp [evalA, fNaturalZr, GorAlg.algMap_c0]
                · intro i _ hne
                  rw [map_mul, map_mul, map_pow, hN1, one_pow, mul_one, GorAlg.mul_c1]
                  simp [evalA, fNaturalZr, GorAlg.algMap_c0, Pi.single_eq_of_ne (Ne.symm hne)]
                · intro habs; exact absurd (Finset.mem_univ t) habs
              · rw [GorAlg.sum_c2]; exact Finset.sum_eq_zero fun i _ => by
                  rw [map_mul, map_mul, map_pow, hN1, one_pow, mul_one, GorAlg.mul_c2]
                  simp [evalA, fNaturalZr, GorAlg.algMap_c2, GorAlg.algMap_c1]
            · intro s _ hne
              rw [map_sum]; exact Finset.sum_eq_zero fun i _ => by simp [evalA, fNaturalZr, hne]
            · intro habs; exact absurd (Finset.mem_univ r) habs
          · simp only [hj1, ↓reduceIte, Submodule.mem_bot] at hu1
            simp [hu1]; rfl
        have hev_h2 : ∀ r : Fin k, evalA K (fNaturalZr (m := m) (L r) r) h2 = ⟨0, 0, u2 r⟩ := by
          intro r
          simp only [h2]; split_ifs with hj2
          · rw [map_sum, Finset.sum_eq_single r]
            · have hN1 := evalA_fNaturalZr_dualNr (m := m) (hL.1 r) r
              have hX2 : evalA K (fNaturalZr (m := m) (L r) r) (MvPolynomial.X (Sum.inr (r, i₀)) ^ 2) = ⟨0, 0, 1⟩ := by
                rw [map_pow]; simp only [evalA, MvPolynomial.aeval_X, fNaturalZr, ↓reduceIte, sq]
                apply GorAlg.ext (by rw [GorAlg.mul_c0]; ring)
                  (funext fun t => by rw [GorAlg.mul_c1]; simp)
                rw [GorAlg.mul_c2]; simp [sum_single_mul_single]
              rw [map_mul, map_mul, map_pow, hN1, one_pow, mul_one, hX2]
              exact GorAlg.ext (by rw [GorAlg.mul_c0]; simp)
                (funext fun t => by rw [GorAlg.mul_c1]; simp [evalA, GorAlg.algMap_c1])
                (by rw [GorAlg.mul_c2, evalA, MvPolynomial.aeval_C, GorAlg.algMap_c0]; simp [GorAlg.algMap_c1])
            · intro s _ hne
              simp [evalA, fNaturalZr, hne]
            · intro habs; exact absurd (Finset.mem_univ r) habs
          · simp only [hj2, ↓reduceIte, Submodule.mem_bot] at hu2
            simp [hu2]; rfl
        have hΦ_eq : ∀ r : Fin k, Φ ⟨πP h0 + h1 + h2, (hπP_hom.add hh1).add hh2⟩ r =
            ⟨evP ⟨h0, hh0⟩ r, u1 r, u2 r⟩ := by
          intro r
          change evalA K (fNaturalZr (m := m) (L r) r) (πP h0 + h1 + h2) = _
          rw [map_add, map_add, hπP_eval r, hev_h1 r, hev_h2 r]
          exact GorAlg.ext (by rw [GorAlg.add_c0, GorAlg.add_c0]; ring)
            (funext fun i => by rw [GorAlg.add_c1, GorAlg.add_c1]; simp)
            (by rw [GorAlg.add_c2, GorAlg.add_c2]; ring)
        apply Prod.ext
        · funext r; exact congrArg GorAlg.c0 (hΦ_eq r)
        · apply Prod.ext
          · funext r; exact congrArg GorAlg.c1 (hΦ_eq r)
          · funext r; exact congrArg GorAlg.c2 (hΦ_eq r)
    have hfin_prod : ∀ {V₁ V₂ : Type u} [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
        [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
        (S₁ : Submodule K V₁) (S₂ : Submodule K V₂),
        Module.finrank K ↥(S₁.prod S₂) = Module.finrank K S₁ + Module.finrank K S₂ := by
      intro V₁ V₂ _ _ _ _ _ _ S₁ S₂
      let eP : ↥(S₁.prod S₂) ≃ₗ[K] S₁ × S₂ :=
        { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
          invFun := fun p => ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      rw [eP.finrank_eq, Module.finrank_prod]
    rw [(Submodule.equivMapOfInjective eCod.toLinearMap eCod.injective (LinearMap.range Φ)).finrank_eq,
        hrange_eq, hfin_prod, hfin_prod, evalP_finrank_eq L hL j]
    have h1 : Module.finrank K ↥(if 1 ≤ j then (⊤ : Submodule K (Fin k → Fin m → K)) else ⊥) =
        if 1 ≤ j then k * m else 0 := by
      by_cases hj1 : 1 ≤ j
      · rw [ite_eq_left hj1, ite_eq_left hj1, finrank_top, Module.finrank_pi_fintype]
        simp
      · rw [ite_eq_right hj1, ite_eq_right hj1]
        exact finrank_bot _ _
    have h2 : Module.finrank K ↥(if 2 ≤ j then (⊤ : Submodule K (Fin k → K)) else ⊥) =
        if 2 ≤ j then k else 0 := by
      by_cases hj2 : 2 ≤ j
      · rw [ite_eq_left hj2, ite_eq_left hj2, finrank_top, Module.finrank_fin_fun]
      · rw [ite_eq_right hj2, ite_eq_right hj2]
        exact finrank_bot _ _
    rw [h1, h2]
    omega
  have hZ_const : ∀ j, max 2 (k - 1) ≤ j → hilbertFn (naturalIdealZ (m := m) L) j = k * (m + 2) := by
    intro j hj
    rw [hZ_HF j, ite_eq_left (by omega), ite_eq_left (by omega), min_eq_left (by omega)]
    ring
  have ⟨hZ_zd, hZ_len⟩ := isZeroDimScheme_and_len hZ_hom hZ_sat (by positivity) hZ_const
  have hcr_le : cactusRank (formF (m := m) d L) ≤ k * (m + 2) := by
    unfold cactusRank
    exact Nat.sInf_le ⟨naturalIdealZ (m := m) L, hZ_zd, hZ_apolar, hZ_len⟩
  have hHF0 : hilbertFn (naturalIdealZ (m := m) L) 0 = 1 := by
    rw [hZ_HF 0, min_eq_right hk, ite_eq_right (by omega), ite_eq_right (by omega)]
  have hHF1 : hilbertFn (naturalIdealZ (m := m) L) 1 = k * m + min k 2 := by
    rw [hZ_HF 1, ite_eq_left (le_refl 1), ite_eq_right (by omega)]
    ring
  have hHFge2 : ∀ j : ℕ, 2 ≤ j → hilbertFn (naturalIdealZ (m := m) L) j = k * (m + 1) + min k (j + 1) := by
    intro j hj
    rw [hZ_HF j, ite_eq_left (by omega), ite_eq_left hj]
    ring
  have hreg : schemeReg (naturalIdealZ (m := m) L) = max 2 (k - 1) := by
    apply schemeReg_eq_of
    · rw [hZ_len]; exact hZ_const _ le_rfl
    · intro j hj
      rw [hZ_len]
      by_cases hj0 : j = 0
      · subst hj0; rw [hHF0]; nlinarith
      · by_cases hj1 : j = 1
        · subst hj1; rw [hHF1]; have : min k 2 ≤ k := min_le_left _ _; nlinarith
        · have hj2 : 2 ≤ j := by omega
          rw [hHFge2 j hj2]
          have hlt : j + 1 < k := by omega
          rw [min_eq_right (le_of_lt hlt)]
          nlinarith
  exact ⟨hpart1, hZ_zd, hZ_len, hZ_apolar, hcr_le, hHF0, hHF1, hHFge2, hreg⟩

/-- Helper for Theorem 1.1(5): explicit `(k - d)km`-dimensional affine moduli family of
length-`k(m + 2)` apolar schemes for all `d ≥ 3, k ≥ d + 1, m ≥ 1`. -/
theorem proof_thm_1_1_moduli_family
    {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {d k m : ℕ} (hd : 3 ≤ d) (hk : d + 1 ≤ k) (hm : 1 ≤ m)
    (L : Fin k → Fin 2 → K) (hL : PairwiseNonProp L) :
    Module.finrank K (syzygySpace (m := m) d L) = (k - d) * k * m ∧
    ∃ Φ : syzygySpace (m := m) d L → Ideal (MvPolynomial (VarIdx k m) K),
      Function.Injective Φ ∧
      ∀ w : syzygySpace (m := m) d L,
        IsZeroDimScheme (Φ w) ∧
        IsApolar (Φ w) (formF (m := m) d L) ∧
        schemeLen (Φ w) = k * (m + 2) := by
  let i₀ : Fin m := ⟨0, hm⟩
  have hfin_syz : Module.finrank K (syzygySpace (m := m) d L) = (k - d) * k * m := by
    let singleMap : (Fin k → K) →ₗ[K] MvPolynomial (VarIdx k m) K :=
      Fintype.linearCombination K fun r : Fin k => linForm (m := m) (L r) ^ (d - 1)
    have hrange_single : Module.finrank K (LinearMap.range singleMap) = d := by
      let basisP : Fin d → MvPolynomial (VarIdx k m) K :=
        fun a => MvPolynomial.X (Sum.inl 0) ^ a.val * MvPolynomial.X (Sum.inl 1) ^ (d - 1 - a.val)
      have hle : Module.finrank K (LinearMap.range singleMap) ≤ d := by
        have hsub : LinearMap.range singleMap ≤ Submodule.span K (Set.range basisP) := by
          rintro _ ⟨c, rfl⟩
          rw [Fintype.linearCombination_apply]
          refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ?_
          unfold linForm
          rw [add_pow]
          refine Submodule.sum_mem _ fun a ha => ?_
          have halt : a < d := by have := Finset.mem_range.mp ha; omega
          have hterm : (MvPolynomial.C (L r 0) * MvPolynomial.X (Sum.inl 0)) ^ a *
              (MvPolynomial.C (L r 1) * MvPolynomial.X (Sum.inl 1)) ^ (d - 1 - a) *
              (((d - 1).choose a : ℕ) : MvPolynomial (VarIdx k m) K) =
              ((L r 0 ^ a * L r 1 ^ (d - 1 - a) * ((d - 1).choose a : K)) •
                basisP ⟨a, halt⟩) := by
            simp only [basisP, mul_pow, ← map_pow, MvPolynomial.smul_eq_C_mul, map_mul, map_natCast]
            ring
          rw [hterm]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a, halt⟩, rfl⟩)
        have hfin_span : Module.Finite K ↥(Submodule.span K (Set.range basisP)) := by
          rw [← Fintype.range_linearCombination]
          infer_instance
        calc Module.finrank K (LinearMap.range singleMap)
            ≤ Module.finrank K (Submodule.span K (Set.range basisP)) := Submodule.finrank_mono hsub
          _ = Module.finrank K (LinearMap.range (Fintype.linearCombination K basisP)) := by
              rw [Fintype.range_linearCombination]
          _ ≤ Module.finrank K (Fin d → K) := LinearMap.finrank_range_le _
          _ = d := Module.finrank_fin_fun K
      have hge : d ≤ Module.finrank K (LinearMap.range singleMap) := by
        obtain ⟨lam, hu⟩ := exists_nonvanishing_shift L hL
        have hinj := ratios_injective L hL hu
        let f_d : (Fin d → K) →ₗ[K] LinearMap.range singleMap :=
          { toFun := fun c =>
              let c' : Fin k → K := fun r => if h : r.val < d then c ⟨r.val, h⟩ else 0
              ⟨singleMap c', ⟨c', rfl⟩⟩
            map_add' := fun c₁ c₂ => Subtype.ext <| by
              change singleMap _ = singleMap _ + singleMap _
              rw [← map_add]
              congr 1; funext r; by_cases h : r.val < d <;> simp [h]
            map_smul' := fun s c => Subtype.ext <| by
              change singleMap _ = s • singleMap _
              rw [← map_smul]
              congr 1; funext r; by_cases h : r.val < d <;> simp [h] }
        have hf_d_inj : Function.Injective f_d := by
          rw [injective_iff_map_eq_zero]
          intro c hc
          have hpoly : ∑ r : Fin d, c r • linForm (k := k) (m := m) (L ⟨r.val, by omega⟩) ^ (d - 1) = 0 := by
            have h0 := congrArg Subtype.val hc
            change singleMap (fun r : Fin k => if h : r.val < d then c ⟨r.val, h⟩ else 0) = 0 at h0
            rw [Fintype.linearCombination_apply] at h0
            rw [← h0]
            symm
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin k => r.val < d)]
            have hrest : ∑ r ∈ Finset.univ.filter (fun r : Fin k => ¬ r.val < d),
                (if h : r.val < d then c ⟨r.val, h⟩ else 0) • linForm (k := k) (m := m) (L r) ^ (d - 1) = 0 :=
              Finset.sum_eq_zero fun r hr => by
                have hnot := (Finset.mem_filter.mp hr).2
                simp [hnot]
            rw [hrest, add_zero]
            refine Finset.sum_bij (fun r hr => ⟨r.val, (Finset.mem_filter.mp hr).2⟩) ?_ ?_ ?_ ?_
            · intro r _; exact Finset.mem_univ _
            · intro r₁ _ r₂ _ h; exact Fin.ext (congrArg (fun x : Fin d => x.val) h)
            · intro r _
              refine ⟨⟨r.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, rfl⟩
            · intro r hr
              have hlt := (Finset.mem_filter.mp hr).2
              simp [hlt]
          let evT : MvPolynomial (VarIdx k m) K →ₐ[K] Polynomial K :=
            MvPolynomial.aeval fun v => match v with
              | Sum.inl 0 => 1
              | Sum.inl 1 => Polynomial.C lam + Polynomial.X
              | Sum.inr _ => 0
          have hT0 : evT (∑ r : Fin d, c r • linForm (k := k) (m := m) (L ⟨r.val, by omega⟩) ^ (d - 1)) = 0 := by
            rw [hpoly, map_zero]
          rw [map_sum] at hT0
          have hev_lin : ∀ r : Fin d,
              evT (linForm (k := k) (m := m) (L ⟨r.val, by omega⟩)) =
                Polynomial.C (L ⟨r.val, by omega⟩ 0 + lam * L ⟨r.val, by omega⟩ 1) +
                  Polynomial.C (L ⟨r.val, by omega⟩ 1) * Polynomial.X := by
            intro r
            simp only [evT, linForm, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
              Polynomial.algebraMap_eq]
            ring
          let αv : Fin d → K := fun r =>
            L ⟨r.val, by omega⟩ 1 / (L ⟨r.val, by omega⟩ 0 + lam * L ⟨r.val, by omega⟩ 1)
          let wv : Fin d → K := fun r =>
            c r * (L ⟨r.val, by omega⟩ 0 + lam * L ⟨r.val, by omega⟩ 1) ^ (d - 1)
          have hcoeff_a : ∀ a : Fin d, ∑ r : Fin d, wv r * αv r ^ a.val = 0 := by
            intro a
            have h0 := congrArg (fun p : Polynomial K => p.coeff a.val) hT0
            rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at h0
            have hbin : ∀ r : Fin d,
                (evT (c r • linForm (k := k) (m := m) (L ⟨r.val, by omega⟩) ^ (d - 1))).coeff a.val =
                  ((d - 1).choose a.val : K) * (wv r * αv r ^ a.val) := by
              intro r
              set r' : Fin k := ⟨r.val, by omega⟩
              rw [map_smul, map_pow, hev_lin r, Polynomial.coeff_smul, smul_eq_mul,
                  add_comm (Polynomial.C (L r' 0 + lam * L r' 1)), add_pow,
                  Polynomial.finsetSum_coeff]
              have ha_mem : a.val ∈ Finset.range ((d - 1) + 1) := Finset.mem_range.mpr (by omega)
              rw [Finset.sum_eq_single a.val]
              · have ha_le : a.val ≤ d - 1 := by omega
                have hterm : (Polynomial.C (L r' 1) * Polynomial.X) ^ a.val *
                    Polynomial.C (L r' 0 + lam * L r' 1) ^ (d - 1 - a.val) *
                    (((d - 1).choose a.val : ℕ) : Polynomial K) =
                    Polynomial.C (((d - 1).choose a.val : K) *
                      (L r' 0 + lam * L r' 1) ^ (d - 1 - a.val) * L r' 1 ^ a.val) *
                      Polynomial.X ^ a.val := by
                  rw [mul_pow, ← map_pow, ← map_pow, map_mul, map_mul, map_natCast]; ring
                rw [hterm, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
                have hu' : L r' 0 + lam * L r' 1 ≠ 0 := hu r'
                have hpow : (L r' 0 + lam * L r' 1) ^ (d - 1) =
                    (L r' 0 + lam * L r' 1) ^ (d - 1 - a.val) * (L r' 0 + lam * L r' 1) ^ a.val := by
                  rw [← pow_add, Nat.sub_add_cancel ha_le]
                simp only [wv, αv, div_pow]
                dsimp only [r'] at hu' hpow ⊢
                rw [hpow]
                field_simp [hu']
              · intro b _ hne
                have hterm : (Polynomial.C (L r' 1) * Polynomial.X) ^ b *
                    Polynomial.C (L r' 0 + lam * L r' 1) ^ (d - 1 - b) *
                    (((d - 1).choose b : ℕ) : Polynomial K) =
                    Polynomial.C (((d - 1).choose b : K) *
                      (L r' 0 + lam * L r' 1) ^ (d - 1 - b) * L r' 1 ^ b) *
                      Polynomial.X ^ b := by
                  rw [mul_pow, ← map_pow, ← map_pow, map_mul, map_mul, map_natCast]; ring
                rw [hterm, Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hne)]
              · intro habs; exact absurd ha_mem habs
            simp_rw [hbin, ← Finset.mul_sum] at h0
            have hch_ne : ((d - 1).choose a.val : K) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
            exact (mul_eq_zero.mp h0).resolve_left hch_ne
          have hvm_mul : (Matrix.transpose (Matrix.vandermonde αv)).mulVec wv = 0 := by
            funext a
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
              Pi.zero_apply]
            have h := hcoeff_a a
            rw [← h]
            exact Finset.sum_congr rfl fun r _ => mul_comm _ _
          have hαv_inj : Function.Injective αv := by
            intro r₁ r₂ h
            have h' : (⟨r₁.val, by omega⟩ : Fin k) = ⟨r₂.val, by omega⟩ := hinj h
            exact Fin.ext (congrArg (fun x : Fin k => x.val) h')
          have hdet_ne : (Matrix.transpose (Matrix.vandermonde αv)).det ≠ 0 := by
            rw [Matrix.det_transpose, Matrix.det_vandermonde]
            rw [Finset.prod_ne_zero_iff]
            intro i _
            rw [Finset.prod_ne_zero_iff]
            intro j hj
            have hij : i < j := Finset.mem_Ioi.mp hj
            exact sub_ne_zero.mpr fun heq => hij.ne (hαv_inj heq.symm)
          have hwv0 : wv = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet_ne hvm_mul
          funext r
          have hr0 : wv r = 0 := congrFun hwv0 r
          exact (mul_eq_zero.mp hr0).resolve_right (pow_ne_zero _ (hu ⟨r.val, by omega⟩))
        calc d = Module.finrank K (Fin d → K) := (Module.finrank_fin_fun K).symm
          _ ≤ Module.finrank K (LinearMap.range singleMap) := LinearMap.finrank_le_finrank_of_injective hf_d_inj
      omega
    have hker_single : Module.finrank K (LinearMap.ker singleMap) = k - d := by
      have hrn := LinearMap.finrank_range_add_finrank_ker singleMap
      rw [hrange_single, Module.finrank_fin_fun] at hrn
      omega
    let eSyz : syzygySpace (m := m) d L ≃ₗ[K] (Fin k × Fin m → LinearMap.ker singleMap) :=
      { toFun := fun w p => ⟨fun r => w.1 r p, by
          have hw := w.2
          dsimp only [syzygySpace] at hw
          rw [LinearMap.mem_ker] at hw
          exact congrFun hw p⟩
        invFun := fun g => ⟨fun r p => (g p).1 r, by
          dsimp only [syzygySpace]
          rw [LinearMap.mem_ker]
          funext p
          exact (g p).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [eSyz.finrank_eq, Module.finrank_pi_fintype]
    simp only [hker_single, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      smul_eq_mul]
    ring
  refine ⟨hfin_syz, ?_⟩
  let Φ : syzygySpace (m := m) d L → Ideal (MvPolynomial (VarIdx k m) K) :=
    fun w => ⨅ r : Fin k, kerGradedEval K (fModuli d L w.1 r)
  refine ⟨Φ, ?_, ?_⟩
  · intro w w' hEq
    have hoff_eq : ∀ (r s : Fin k) (j : Fin m), s ≠ r → w.1 r (s, j) = w'.1 r (s, j) := by
      intro r s j hsr
      let Pr : MvPolynomial (VarIdx k m) K :=
        ∏ t ∈ Finset.univ.erase r, dualMu (k := k) (m := m) (L t)
      let N := dualNr (k := k) (m := m) (hL.1 r)
      let h : MvPolynomial (VarIdx k m) K :=
        Pr * (N * MvPolynomial.X (Sum.inr (s, j)) -
          MvPolynomial.C (((d - 1 : ℕ) : K) / 2 * w.1 r (s, j)) *
            MvPolynomial.X (Sum.inr (r, i₀)) ^ 2)
      have hh_mem : h ∈ Φ w := by
        rw [Ideal.mem_iInf]
        intro t
        rw [kerGradedEval, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]
        by_cases ht : t = r
        · subst ht
          have h2 : gradedEval K (fModuli d L w.1 t)
              (N * MvPolynomial.X (Sum.inr (s, j)) -
                MvPolynomial.C (((d - 1 : ℕ) : K) / 2 * w.1 t (s, j)) *
                  MvPolynomial.X (Sum.inr (t, i₀)) ^ 2) = 0 := by
            have hhom2 : (N * MvPolynomial.X (Sum.inr (s, j)) -
                MvPolynomial.C (((d - 1 : ℕ) : K) / 2 * w.1 t (s, j)) *
                  MvPolynomial.X (Sum.inr (t, i₀)) ^ 2).IsHomogeneous 2 := by
              refine ((dualNr_isHomogeneous (hL.1 t)).mul (MvPolynomial.isHomogeneous_X K (Sum.inr (s, j)))).sub ?_
              have h1 := (MvPolynomial.isHomogeneous_C (VarIdx k m) (((d - 1 : ℕ) : K) / 2 * w.1 t (s, j))).mul
                ((MvPolynomial.isHomogeneous_X K (Sum.inr (t, i₀))).pow 2)
              simpa using h1
            rw [gradedEval_isHomogeneous _ hhom2]
            have hev0 : evalA K (fModuli d L w.1 t)
                (N * MvPolynomial.X (Sum.inr (s, j)) -
                  MvPolynomial.C (((d - 1 : ℕ) : K) / 2 * w.1 t (s, j)) *
                    MvPolynomial.X (Sum.inr (t, i₀)) ^ 2) = 0 := by
              have hN1 : evalA K (fModuli d L w.1 t) N = 1 := by
                simp only [N, dualNr, evalA, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, fModuli]
                exact GorAlg.ext (by rw [GorAlg.mul_c0, GorAlg.algMap_c0, GorAlg.one_c0]; exact inv_mul_cancel₀ (pickNzCoord (hL.1 t)).2)
                  (funext fun i => by rw [GorAlg.mul_c1, GorAlg.algMap_c1, GorAlg.one_c1]; simp)
                  (by rw [GorAlg.mul_c2, GorAlg.algMap_c2, GorAlg.one_c2]; simp [GorAlg.algMap_c1])
              have hX2 : evalA K (fModuli d L w.1 t) (MvPolynomial.X (Sum.inr (t, i₀)) ^ 2) = ⟨0, 0, 1⟩ := by
                rw [map_pow]; simp only [evalA, MvPolynomial.aeval_X, fModuli, ↓reduceIte, sq]
                apply GorAlg.ext (by rw [GorAlg.mul_c0]; ring)
                  (funext fun i => by rw [GorAlg.mul_c1]; simp)
                rw [GorAlg.mul_c2]; simp [sum_single_mul_single]
              rw [map_sub, map_mul, map_mul, hN1, one_mul, hX2]
              simp only [evalA, MvPolynomial.aeval_C, MvPolynomial.aeval_X, fModuli, hsr, ↓reduceIte]
              apply GorAlg.ext (by rw [GorAlg.sub_c0, GorAlg.mul_c0, GorAlg.zero_c0]; simp)
                (funext fun i => by rw [GorAlg.sub_c1, GorAlg.mul_c1, GorAlg.zero_c1]; simp)
                (by rw [GorAlg.sub_c2, GorAlg.mul_c2, GorAlg.algMap_c0, GorAlg.zero_c2]; simp)
            rw [hev0, map_zero, zero_mul]
          rw [h2, mul_zero]
        · have hPr0 : gradedEval K (fModuli d L w.1 t) Pr = 0 := by
            rw [map_prod]
            apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨ht, Finset.mem_univ t⟩)
            have hmu_hom : (dualMu (k := k) (m := m) (L t)).IsHomogeneous 1 := by
              have h0 : (MvPolynomial.C (L t 1) * MvPolynomial.X (Sum.inl 0 : VarIdx k m)).IsHomogeneous 1 := by
                simpa using (MvPolynomial.isHomogeneous_C (VarIdx k m) (L t 1)).mul
                  (MvPolynomial.isHomogeneous_X K (Sum.inl 0 : VarIdx k m))
              have h1 : (MvPolynomial.C (L t 0) * MvPolynomial.X (Sum.inl 1 : VarIdx k m)).IsHomogeneous 1 := by
                simpa using (MvPolynomial.isHomogeneous_C (VarIdx k m) (L t 0)).mul
                  (MvPolynomial.isHomogeneous_X K (Sum.inl 1 : VarIdx k m))
              exact h0.sub h1
            rw [gradedEval_isHomogeneous _ hmu_hom]
            have hev0 : evalA K (fModuli d L w.1 t) (dualMu (L t)) = 0 := by
              simp only [dualMu, evalA, map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, fModuli]
              apply GorAlg.ext (by rw [GorAlg.sub_c0, GorAlg.mul_c0, GorAlg.mul_c0, GorAlg.algMap_c0, GorAlg.algMap_c0, GorAlg.zero_c0]; ring)
                (funext fun i => by rw [GorAlg.sub_c1, GorAlg.mul_c1, GorAlg.mul_c1, GorAlg.algMap_c1, GorAlg.algMap_c1, GorAlg.zero_c1]; simp)
                (by rw [GorAlg.sub_c2, GorAlg.mul_c2, GorAlg.mul_c2, GorAlg.algMap_c2, GorAlg.algMap_c2, GorAlg.zero_c2]; simp [GorAlg.algMap_c1])
            rw [hev0, map_zero, zero_mul]
          rw [hPr0, zero_mul]
      rw [hEq, Ideal.mem_iInf] at hh_mem
      have hmem_r := hh_mem r
      have hPr_hom : Pr.IsHomogeneous (k - 1) := by
        have hcard : (Finset.univ.erase r).card = k - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin]
        have h : ∀ s : Finset (Fin k), (∏ t ∈ s, dualMu (k := k) (m := m) (L t)).IsHomogeneous s.card := by
          intro s; induction s using Finset.induction_on with
          | empty => simpa using MvPolynomial.isHomogeneous_one (VarIdx k m) K
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
            have hmu_hom : (dualMu (k := k) (m := m) (L a)).IsHomogeneous 1 := by
              have h0 : (MvPolynomial.C (L a 1) * MvPolynomial.X (Sum.inl 0 : VarIdx k m)).IsHomogeneous 1 := by
                simpa using (MvPolynomial.isHomogeneous_C (VarIdx k m) (L a 1)).mul
                  (MvPolynomial.isHomogeneous_X K (Sum.inl 0 : VarIdx k m))
              have h1 : (MvPolynomial.C (L a 0) * MvPolynomial.X (Sum.inl 1 : VarIdx k m)).IsHomogeneous 1 := by
                simpa using (MvPolynomial.isHomogeneous_C (VarIdx k m) (L a 0)).mul
                  (MvPolynomial.isHomogeneous_X K (Sum.inl 1 : VarIdx k m))
              exact h0.sub h1
            exact hmu_hom.mul ih
        simpa [hcard] using h (Finset.univ.erase r)
      have h2_hom : (N * MvPolynomial.X (Sum.inr (s, j)) -
          MvPolynomial.C (((d - 1 : ℕ) : K) / 2 * w.1 r (s, j)) *
            MvPolynomial.X (Sum.inr (r, i₀)) ^ 2).IsHomogeneous 2 := by
        refine ((dualNr_isHomogeneous (hL.1 r)).mul (MvPolynomial.isHomogeneous_X K (Sum.inr (s, j)))).sub ?_
        have h1 := (MvPolynomial.isHomogeneous_C (VarIdx k m) (((d - 1 : ℕ) : K) / 2 * w.1 r (s, j))).mul
          ((MvPolynomial.isHomogeneous_X K (Sum.inr (r, i₀))).pow 2)
        simpa using h1
      have hh_hom : h.IsHomogeneous ((k - 1) + 2) := hPr_hom.mul h2_hom
      have hev0 : evalA K (fModuli d L w'.1 r) h = 0 := by
        have h0 := (mem_kerGradedEval_iff _ h).mp hmem_r ((k - 1) + 2)
        rwa [MvPolynomial.homogeneousComponent_of_mem hh_hom, ite_eq_left rfl] at h0
      rw [map_mul] at hev0
      have hPr_eval : evalA K (fModuli d L w'.1 r) Pr =
          ⟨∏ t ∈ Finset.univ.erase r, (L t 1 * L r 0 - L t 0 * L r 1), 0, 0⟩ := by
        rw [map_prod]
        have hprod : ∀ S : Finset (Fin k),
            ∏ t ∈ S, evalA K (fModuli d L w'.1 r) (dualMu (L t)) =
              ⟨∏ t ∈ S, (L t 1 * L r 0 - L t 0 * L r 1), 0, 0⟩ := by
          intro S; induction S using Finset.induction_on with
          | empty => rfl
          | insert a S ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha, ih]
            have ha_eval : evalA K (fModuli d L w'.1 r) (dualMu (L a)) =
                ⟨L a 1 * L r 0 - L a 0 * L r 1, 0, 0⟩ := by
              simp only [dualMu, evalA, map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, fModuli]
              exact GorAlg.ext (by rw [GorAlg.sub_c0, GorAlg.mul_c0, GorAlg.mul_c0, GorAlg.algMap_c0, GorAlg.algMap_c0])
                (funext fun i => by rw [GorAlg.sub_c1, GorAlg.mul_c1, GorAlg.mul_c1, GorAlg.algMap_c1, GorAlg.algMap_c1]; simp)
                (by rw [GorAlg.sub_c2, GorAlg.mul_c2, GorAlg.mul_c2, GorAlg.algMap_c2, GorAlg.algMap_c2]; simp [GorAlg.algMap_c1])
            rw [ha_eval]
            exact GorAlg.ext (by rw [GorAlg.mul_c0])
              (funext fun i => by rw [GorAlg.mul_c1]; simp)
              (by rw [GorAlg.mul_c2]; simp)
        exact hprod _
      have hPr_ne : (∏ t ∈ Finset.univ.erase r, (L t 1 * L r 0 - L t 0 * L r 1)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro t ht hdet
        have htr : t ≠ r := (Finset.mem_erase.mp ht).1
        have hdet' : L t 1 * L r 0 = L t 0 * L r 1 := sub_eq_zero.mp hdet
        by_cases hr0 : L r 0 = 0
        · have hr1 : L r 1 ≠ 0 := fun h1 => hL.1 r (funext fun i => by fin_cases i <;> assumption)
          have ht0 : L t 0 = 0 := by
            rw [hr0, mul_zero] at hdet'
            exact (mul_eq_zero.mp hdet'.symm).resolve_right hr1
          apply hL.2 t r htr (L t 1 / L r 1)
          funext i; fin_cases i
          · simp [ht0, hr0]
          · simp [div_mul_cancel₀ _ hr1]
        · apply hL.2 t r htr (L t 0 / L r 0)
          funext i; fin_cases i
          · simp [div_mul_cancel₀ _ hr0]
          · simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hr0]; exact hdet'
      have h2_eval : evalA K (fModuli d L w'.1 r)
          (N * MvPolynomial.X (Sum.inr (s, j)) -
            MvPolynomial.C (((d - 1 : ℕ) : K) / 2 * w.1 r (s, j)) *
              MvPolynomial.X (Sum.inr (r, i₀)) ^ 2) =
          ⟨0, 0, ((d - 1 : ℕ) : K) / 2 * (w'.1 r (s, j) - w.1 r (s, j))⟩ := by
        have hN1 : evalA K (fModuli d L w'.1 r) N = 1 := by
          simp only [N, dualNr, evalA, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, fModuli]
          exact GorAlg.ext (by rw [GorAlg.mul_c0, GorAlg.algMap_c0, GorAlg.one_c0]; exact inv_mul_cancel₀ (pickNzCoord (hL.1 r)).2)
            (funext fun i => by rw [GorAlg.mul_c1, GorAlg.algMap_c1, GorAlg.one_c1]; simp)
            (by rw [GorAlg.mul_c2, GorAlg.algMap_c2, GorAlg.one_c2]; simp [GorAlg.algMap_c1])
        have hX2 : evalA K (fModuli d L w'.1 r) (MvPolynomial.X (Sum.inr (r, i₀)) ^ 2) = ⟨0, 0, 1⟩ := by
          rw [map_pow]; simp only [evalA, MvPolynomial.aeval_X, fModuli, ↓reduceIte, sq]
          apply GorAlg.ext (by rw [GorAlg.mul_c0]; ring)
            (funext fun i => by rw [GorAlg.mul_c1]; simp)
          rw [GorAlg.mul_c2]; simp [sum_single_mul_single]
        rw [map_sub, map_mul, map_mul, hN1, one_mul, hX2]
        simp only [evalA, MvPolynomial.aeval_C, MvPolynomial.aeval_X, fModuli, hsr, ↓reduceIte]
        apply GorAlg.ext (by rw [GorAlg.sub_c0, GorAlg.mul_c0]; simp)
          (funext fun i => by rw [GorAlg.sub_c1, GorAlg.mul_c1]; simp)
          (by rw [GorAlg.sub_c2, GorAlg.mul_c2, GorAlg.algMap_c0]; simp; ring)
      rw [hPr_eval, h2_eval] at hev0
      have hc2 := congrArg GorAlg.c2 hev0
      rw [GorAlg.mul_c2, GorAlg.zero_c2] at hc2
      have hc2' : (∏ t ∈ Finset.univ.erase r, (L t 1 * L r 0 - L t 0 * L r 1)) *
          (((d - 1 : ℕ) : K) / 2 * (w'.1 r (s, j) - w.1 r (s, j))) = 0 := by
        simpa using hc2
      have hfactor := (mul_eq_zero.mp hc2').resolve_left hPr_ne
      have hd1_ne : ((d - 1 : ℕ) : K) / 2 ≠ 0 := by
        apply div_ne_zero
        · exact Nat.cast_ne_zero.mpr (by omega)
        · exact two_ne_zero
      have hsub0 := (mul_eq_zero.mp hfactor).resolve_left hd1_ne
      exact (sub_eq_zero.mp hsub0).symm
    apply Subtype.ext
    funext r p
    rcases p with ⟨s, j⟩
    by_cases hsr : s = r
    · subst hsr
      have hw := congrFun (LinearMap.mem_ker.mp w.2) (s, j)
      have hw' := congrFun (LinearMap.mem_ker.mp w'.2) (s, j)
      simp only [syzygyMap, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        Fintype.linearCombination_apply, Pi.zero_apply] at hw hw'
      have hdiff : ∑ t : Fin k, (w.1 t (s, j) - w'.1 t (s, j)) • linForm (k := k) (m := m) (L t) ^ (d - 1) = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib, hw, hw', sub_self]
      rw [Finset.sum_eq_single s] at hdiff
      · have hlin_ne : linForm (k := k) (m := m) (L s) ^ (d - 1) ≠ 0 := by
          apply pow_ne_zero
          intro h0
          apply hL.1 s
          funext i
          have hc := congrArg (MvPolynomial.eval (Pi.single (Sum.inl i) (1 : K))) h0
          fin_cases i <;> simpa [linForm, Pi.single_apply] using hc
        have hsub0 : w.1 s (s, j) - w'.1 s (s, j) = 0 := (smul_eq_zero.mp hdiff).resolve_right hlin_ne
        exact sub_eq_zero.mp hsub0
      · intro t _ hts
        rw [hoff_eq t s j (Ne.symm hts), sub_self, zero_smul]
      · intro habs; exact absurd (Finset.mem_univ s) habs
    · exact hoff_eq r s j hsr
  · intro w
    have hhom : IsHomogeneousIdeal (Φ w) :=
      isHomogeneousIdeal_iInf _ fun r => isHomogeneousIdeal_kerGradedEval _
    have hsat : IsSaturated (Φ w) :=
      isSaturated_iInf _ fun r =>
        let a := pickNzCoord (hL.1 r)
        isSaturated_kerGradedEval (fModuli d L w.1 r) (a₀ := Sum.inl a.1)
          ((gorAlg_isUnit_iff _).mpr a.2)
    have hapolar : IsApolar (Φ w) (formF (m := m) d L) := by
      have hsum_eq : ∑ r : Fin k,
          (linForm (m := m) (L r) ^ (d - 2) * quadBlock r +
            linForm (m := m) (L r) ^ (d - 1) *
              ∑ p : Fin k × Fin m, MvPolynomial.C (w.1 r p) * MvPolynomial.X (Sum.inr p)) =
          formF (m := m) d L := by
        rw [Finset.sum_add_distrib]
        have hsyz0 : ∑ r : Fin k, linForm (m := m) (L r) ^ (d - 1) *
            ∑ p : Fin k × Fin m, MvPolynomial.C (w.1 r p) * MvPolynomial.X (Sum.inr p) = 0 := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_eq_zero; intro p _
          have hp := congrFun (LinearMap.mem_ker.mp w.2) p
          simp only [syzygyMap, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
            Fintype.linearCombination_apply, Pi.zero_apply] at hp
          have hfac : ∑ r : Fin k, linForm (m := m) (L r) ^ (d - 1) *
              (MvPolynomial.C (w.1 r p) * MvPolynomial.X (Sum.inr p)) =
              (∑ r : Fin k, w.1 r p • linForm (m := m) (L r) ^ (d - 1)) * MvPolynomial.X (Sum.inr p) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [MvPolynomial.smul_eq_C_mul]; ring
          rw [hfac, hp, zero_mul]
        rw [hsyz0, add_zero]; rfl
      rw [← hsum_eq]
      exact isApolar_iInf_sum _ _ fun r => isApolar_ker_fModuli hd L w.1 r
    have hHF : ∀ j : ℕ, max 2 (k - 1) ≤ j → hilbertFn (Φ w) j = k * (m + 2) := by
      intro j hj
      rw [hilbertFn_iInf_kerGradedEval]
      set Ψ : MvPolynomial.homogeneousSubmodule (VarIdx k m) K j →ₗ[K] (Fin k → GorAlg K (Fin m)) :=
        LinearMap.pi fun r : Fin k =>
          (evalA K (fModuli d L w.1 r)).toLinearMap.comp
            (MvPolynomial.homogeneousSubmodule (VarIdx k m) K j).subtype
      have hsurj : Function.Surjective Ψ := by
        have hhit2 : ∀ u2 : Fin k → K, (fun r : Fin k => (⟨0, 0, u2 r⟩ : GorAlg K (Fin m))) ∈ LinearMap.range Ψ := by
          intro u2
          let h2 : MvPolynomial (VarIdx k m) K :=
            ∑ r : Fin k, MvPolynomial.C (u2 r) * dualNr (hL.1 r) ^ (j - 2) * MvPolynomial.X (Sum.inr (r, i₀)) ^ 2
          have hh2 : h2.IsHomogeneous j := by
            apply MvPolynomial.IsHomogeneous.sum; intro r _
            have h := ((MvPolynomial.isHomogeneous_C (VarIdx k m) (u2 r)).mul
              ((dualNr_isHomogeneous (hL.1 r)).pow (j - 2))).mul ((MvPolynomial.isHomogeneous_X K (Sum.inr (r, i₀))).pow 2)
            have : 0 + 1 * (j - 2) + 1 * 2 = j := by omega
            rwa [this] at h
          refine ⟨⟨h2, hh2⟩, funext fun r => ?_⟩
          change evalA K (fModuli d L w.1 r) h2 = ⟨0, 0, u2 r⟩
          rw [map_sum, Finset.sum_eq_single r]
          · have hN1 : evalA K (fModuli d L w.1 r) (dualNr (hL.1 r)) = 1 := by
              simp only [dualNr, evalA, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, fModuli]
              exact GorAlg.ext (by rw [GorAlg.mul_c0, GorAlg.algMap_c0, GorAlg.one_c0]; exact inv_mul_cancel₀ (pickNzCoord (hL.1 r)).2)
                (funext fun i => by rw [GorAlg.mul_c1, GorAlg.algMap_c1, GorAlg.one_c1]; simp)
                (by rw [GorAlg.mul_c2, GorAlg.algMap_c2, GorAlg.one_c2]; simp [GorAlg.algMap_c1])
            have hX2 : evalA K (fModuli d L w.1 r) (MvPolynomial.X (Sum.inr (r, i₀)) ^ 2) = ⟨0, 0, 1⟩ := by
              rw [map_pow]; simp only [evalA, MvPolynomial.aeval_X, fModuli, ↓reduceIte, sq]
              apply GorAlg.ext (by rw [GorAlg.mul_c0]; ring)
                (funext fun i => by rw [GorAlg.mul_c1]; simp)
              rw [GorAlg.mul_c2]; simp [sum_single_mul_single]
            rw [map_mul, map_mul, map_pow, hN1, one_pow, mul_one, hX2]
            exact GorAlg.ext (by rw [GorAlg.mul_c0]; simp)
              (funext fun i => by rw [GorAlg.mul_c1]; simp [evalA, GorAlg.algMap_c1])
              (by rw [GorAlg.mul_c2, evalA, MvPolynomial.aeval_C, GorAlg.algMap_c0]; simp [GorAlg.algMap_c1])
          · intro s _ hne
            have hX2_0 : evalA K (fModuli d L w.1 r) (MvPolynomial.X (Sum.inr (s, i₀)) ^ 2) = 0 := by
              rw [map_pow]; simp only [evalA, MvPolynomial.aeval_X, fModuli, hne, ↓reduceIte, sq]
              exact GorAlg.ext (by rw [GorAlg.mul_c0, GorAlg.zero_c0]; ring)
                (funext fun i => by rw [GorAlg.mul_c1, GorAlg.zero_c1]; simp)
                (by rw [GorAlg.mul_c2, GorAlg.zero_c2]; simp)
            rw [map_mul, hX2_0, mul_zero]
          · intro habs; exact absurd (Finset.mem_univ r) habs
        have hhit1 : ∀ u1 : Fin k → Fin m → K, (fun r : Fin k => (⟨0, u1 r, 0⟩ : GorAlg K (Fin m))) ∈ LinearMap.range Ψ := by
          intro u1
          let h1 : MvPolynomial (VarIdx k m) K :=
            ∑ r : Fin k, ∑ i : Fin m, MvPolynomial.C (u1 r i) * dualNr (hL.1 r) ^ (j - 1) * MvPolynomial.X (Sum.inr (r, i))
          have hh1 : h1.IsHomogeneous j := by
            apply MvPolynomial.IsHomogeneous.sum; intro r _
            apply MvPolynomial.IsHomogeneous.sum; intro i _
            have h := ((MvPolynomial.isHomogeneous_C (VarIdx k m) (u1 r i)).mul
              ((dualNr_isHomogeneous (hL.1 r)).pow (j - 1))).mul (MvPolynomial.isHomogeneous_X K (Sum.inr (r, i)))
            have : 0 + 1 * (j - 1) + 1 = j := by omega
            rwa [this] at h
          have hmem1 : Ψ ⟨h1, hh1⟩ ∈ LinearMap.range Ψ := ⟨⟨h1, hh1⟩, rfl⟩
          have hc0_0 : ∀ r : Fin k, (Ψ ⟨h1, hh1⟩ r).c0 = 0 := by
            intro r
            change (evalA K (fModuli d L w.1 r) h1).c0 = 0
            rw [map_sum, GorAlg.sum_c0]
            apply Finset.sum_eq_zero; intro s _
            rw [map_sum, GorAlg.sum_c0]
            apply Finset.sum_eq_zero; intro i _
            rw [map_mul, map_mul, map_pow, GorAlg.mul_c0]
            have hX0 : (evalA K (fModuli d L w.1 r) (MvPolynomial.X (Sum.inr (s, i)))).c0 = 0 := by
              simp only [evalA, MvPolynomial.aeval_X, fModuli]; split_ifs <;> rfl
            rw [hX0, mul_zero]
          have hc1_eq : ∀ r : Fin k, (Ψ ⟨h1, hh1⟩ r).c1 = u1 r := by
            intro r
            funext t
            change (evalA K (fModuli d L w.1 r) h1).c1 t = u1 r t
            rw [map_sum, GorAlg.sum_c1, Finset.sum_eq_single r]
            · rw [map_sum, GorAlg.sum_c1]
              have hN1 : evalA K (fModuli d L w.1 r) (dualNr (hL.1 r)) = 1 := by
                simp only [dualNr, evalA, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, fModuli]
                exact GorAlg.ext (by rw [GorAlg.mul_c0, GorAlg.algMap_c0, GorAlg.one_c0]; exact inv_mul_cancel₀ (pickNzCoord (hL.1 r)).2)
                  (funext fun i => by rw [GorAlg.mul_c1, GorAlg.algMap_c1, GorAlg.one_c1]; simp)
                  (by rw [GorAlg.mul_c2, GorAlg.algMap_c2, GorAlg.one_c2]; simp [GorAlg.algMap_c1])
              rw [Finset.sum_eq_single t]
              · rw [map_mul, map_mul, map_pow, hN1, one_pow, mul_one, GorAlg.mul_c1]
                simp [evalA, fModuli, GorAlg.algMap_c0]
              · intro i _ hne
                rw [map_mul, map_mul, map_pow, hN1, one_pow, mul_one, GorAlg.mul_c1]
                simp [evalA, fModuli, GorAlg.algMap_c0, Pi.single_eq_of_ne (Ne.symm hne)]
              · intro habs; exact absurd (Finset.mem_univ t) habs
            · intro s _ hne
              rw [map_sum, GorAlg.sum_c1]
              apply Finset.sum_eq_zero; intro i _
              have hX : evalA K (fModuli d L w.1 r) (MvPolynomial.X (Sum.inr (s, i))) =
                  ⟨0, 0, ((d - 1 : ℕ) : K) / 2 * w.1 r (s, i)⟩ := by
                simp [evalA, fModuli, hne]
              rw [map_mul, hX, GorAlg.mul_c1]; simp
            · intro habs; exact absurd (Finset.mem_univ r) habs
          have hmem2 := hhit2 (fun r => (Ψ ⟨h1, hh1⟩ r).c2)
          have hsub := Submodule.sub_mem (LinearMap.range Ψ) hmem1 hmem2
          convert hsub using 1
          funext r
          exact GorAlg.ext (by rw [Pi.sub_apply, GorAlg.sub_c0, hc0_0 r]; ring)
            (funext fun i => by rw [Pi.sub_apply, GorAlg.sub_c1, hc1_eq r]; simp)
            (by rw [Pi.sub_apply, GorAlg.sub_c2]; ring)
        have hhit0 : ∀ u0 : Fin k → K, (fun r : Fin k => (⟨u0 r, 0, 0⟩ : GorAlg K (Fin m))) ∈ LinearMap.range Ψ := by
          intro u0
          let evP : MvPolynomial.homogeneousSubmodule (VarIdx k m) K j →ₗ[K] (Fin k → K) :=
            { toFun := fun h r => MvPolynomial.eval (pointVec (L r)) h.1
              map_add' := fun x y => funext fun r => map_add _ _ _
              map_smul' := fun c x => funext fun r => by simp }
          have hev_surj : Function.Surjective evP := by
            rw [← LinearMap.range_eq_top]
            apply Submodule.eq_top_of_finrank_eq
            rw [evalP_finrank_eq L hL j, Module.finrank_fin_fun, min_eq_left (by omega)]
          obtain ⟨⟨h0, hh0⟩, hu0⟩ := hev_surj u0
          let πP : MvPolynomial (VarIdx k m) K →ₐ[K] MvPolynomial (VarIdx k m) K :=
            MvPolynomial.aeval fun v => match v with
              | Sum.inl i => MvPolynomial.X (Sum.inl i)
              | Sum.inr _ => 0
          have hπP_hom : (πP h0).IsHomogeneous j := by
            rw [h0.as_sum, map_sum]
            apply MvPolynomial.IsHomogeneous.sum; intro α hα
            have hdeg : Finsupp.weight (1 : VarIdx k m → ℕ) α = j := hh0 (MvPolynomial.mem_support_iff.mp hα)
            simp only [πP, MvPolynomial.aeval_monomial]
            by_cases hU : ∃ p, α (Sum.inr p) ≠ 0
            · obtain ⟨p, hp⟩ := hU
              have h0' : Finsupp.prod α (fun v n => (match v with | Sum.inl i => MvPolynomial.X (Sum.inl i) | Sum.inr _ => (0 : MvPolynomial (VarIdx k m) K)) ^ n) = 0 := by
                rw [Finsupp.prod]; apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hp); simp [zero_pow hp]
              rw [h0', mul_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
            · push Not at hU
              rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type, Fin.prod_univ_two]
              have h1 : ∏ p : Fin k × Fin m, (0 : MvPolynomial (VarIdx k m) K) ^ α (Sum.inr p) = 1 :=
                Finset.prod_eq_one fun p _ => by rw [hU p, pow_zero]
              rw [h1, mul_one]
              have hPdeg : α (Sum.inl 0) + α (Sum.inl 1) = j := by
                rw [weight1_eq_fintype_sum, Fintype.sum_sum_type, Fin.sum_univ_two] at hdeg
                have hz : ∑ p : Fin k × Fin m, α (Sum.inr p) = 0 := Finset.sum_eq_zero fun p _ => hU p
                omega
              have hhom := (MvPolynomial.isHomogeneous_C (VarIdx k m) (h0.coeff α)).mul
                (((MvPolynomial.isHomogeneous_X K (Sum.inl 0 : VarIdx k m)).pow (α (Sum.inl 0))).mul
                  ((MvPolynomial.isHomogeneous_X K (Sum.inl 1 : VarIdx k m)).pow (α (Sum.inl 1))))
              have : 0 + (1 * α (Sum.inl 0) + 1 * α (Sum.inl 1)) = j := by omega
              rwa [this] at hhom
          refine ⟨⟨πP h0, hπP_hom⟩, funext fun r => ?_⟩
          change evalA K (fModuli d L w.1 r) (πP h0) = ⟨u0 r, 0, 0⟩
          rw [← congrFun hu0 r]
          let lift0 : K →ₐ[K] GorAlg K (Fin m) := Algebra.ofId K (GorAlg K (Fin m))
          change ((evalA K (fModuli d L w.1 r)).comp πP) h0 = (lift0.comp (MvPolynomial.aeval (pointVec (L r)))) h0
          congr 1; ext v
          cases v with
          | inl i => simp [πP, evalA, lift0, pointVec]; rfl
          | inr p => simp [πP, evalA, lift0, pointVec]
        intro g
        have hsum := Submodule.add_mem (LinearMap.range Ψ)
          (Submodule.add_mem (LinearMap.range Ψ) (hhit0 fun r => (g r).c0) (hhit1 fun r => (g r).c1))
          (hhit2 fun r => (g r).c2)
        have hgeq : (fun r : Fin k => (⟨(g r).c0, 0, 0⟩ : GorAlg K (Fin m))) +
            (fun r : Fin k => (⟨0, (g r).c1, 0⟩ : GorAlg K (Fin m))) +
            (fun r : Fin k => (⟨0, 0, (g r).c2⟩ : GorAlg K (Fin m))) = g := by
          funext r
          exact GorAlg.ext (by rw [Pi.add_apply, Pi.add_apply, GorAlg.add_c0, GorAlg.add_c0]; ring)
            (funext fun i => by rw [Pi.add_apply, Pi.add_apply, GorAlg.add_c1, GorAlg.add_c1]; simp)
            (by rw [Pi.add_apply, Pi.add_apply, GorAlg.add_c2, GorAlg.add_c2]; ring)
        rw [hgeq] at hsum
        exact hsum
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi_fintype]
      simp [gorAlg_finrank, Fintype.card_fin]
    have hkpos : 0 < k := by omega
    have ⟨hzd, hlen⟩ := isZeroDimScheme_and_len hhom hsat (by positivity) hHF
    exact ⟨hzd, hapolar, hlen⟩

end NaturalZAndModuli

/-! ### Section 6: Theorem 1.2 (Exact Degree Sharpness at `d ∈ {1, 2}`) -/

section DegreeSharpness

variable {K : Type u} [Field K] {ι : Type v}

private lemma X_eq_mon (a : ι) :
    (MvPolynomial.X a : MvPolynomial ι K) = MvPolynomial.monomial (Finsupp.single a 1) 1 := rfl

private lemma constantCoeff_smul (c : K) (p : MvPolynomial ι K) :
    MvPolynomial.constantCoeff (c • p) = c * MvPolynomial.constantCoeff p := by
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.constantCoeff_C]

private lemma eval_smul_poly (v : ι → K) (c : K) (p : MvPolynomial ι K) :
    MvPolynomial.eval v (c • p) = c * MvPolynomial.eval v p := by
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]

private lemma apolarAct_smul_right (h : MvPolynomial ι K) (c : K) (F : MvPolynomial ι K) :
    apolarAct h (c • F) = c • apolarAct h F := by
  unfold apolarAct
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [apolarMonomial_smul, smul_comm]

private lemma finiteDimensional_homogeneousSubmodule [Fintype ι] (j : ℕ) :
    FiniteDimensional K (MvPolynomial.homogeneousSubmodule ι K j) := by
  classical
  let φ : MvPolynomial.homogeneousSubmodule ι K j →ₗ[K] ((ι → Fin (j + 1)) → K) :=
    { toFun := fun h g => h.1.coeff (Finsupp.equivFunOnFinite.symm fun a => (g a).val)
      map_add' := fun x y => funext fun g => by
        change (x.1 + y.1).coeff _ = x.1.coeff _ + y.1.coeff _
        rw [AddMonoidAlgebra.coeff_add]; rfl
      map_smul' := fun c x => funext fun g => by simp }
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro ⟨h, hh⟩ h0
    apply Subtype.ext
    ext α
    change h.coeff α = (0 : MvPolynomial ι K).coeff α
    rw [AddMonoidAlgebra.coeff_zero]
    change h.coeff α = 0
    by_contra hne
    have hw := hh hne
    rw [weight1_eq_fintype_sum] at hw
    let g : ι → Fin (j + 1) := fun a =>
      ⟨α a, by
        have hle := Finset.single_le_sum (f := fun x => α x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
        omega⟩
    have hαeq : Finsupp.equivFunOnFinite.symm (fun a => (g a).val) = α := by
      ext a; rfl
    have hg0 := congrFun h0 g
    change h.coeff (Finsupp.equivFunOnFinite.symm fun a => (g a).val) = 0 at hg0
    rw [hαeq] at hg0
    exact hne hg0
  exact Module.Finite.of_injective φ hφ_inj

private lemma apolarAct_X_monomial [DecidableEq ι] (a : ι) (α : ι →₀ ℕ) (c : K) :
    apolarAct (MvPolynomial.X a) (MvPolynomial.monomial α c) =
      if 0 < α a then
        MvPolynomial.monomial (α - Finsupp.single a 1) (c * (α a : K))
      else 0 := by
  rw [X_eq_mon, apolarAct_monomial_left, one_smul, apolarMonomial_monomial]
  have hle_iff : Finsupp.single a 1 ≤ α ↔ 0 < α a := by
    constructor
    · intro h
      have ha := h a
      simp only [Finsupp.single_eq_same] at ha
      omega
    · intro h b
      by_cases hba : b = a
      · subst hba; simp only [Finsupp.single_eq_same]; omega
      · simp [Finsupp.single_eq_of_ne hba]
  have hsupp : (Finsupp.single a (1 : ℕ)).support = {a} := by
    ext b; simp
  by_cases hα : 0 < α a
  · rw [ite_eq_left (hle_iff.mpr hα), ite_eq_left hα, hsupp, Finset.prod_singleton,
        Finsupp.single_eq_same, Nat.descFactorial_one]
  · rw [ite_eq_right (fun h => hα (hle_iff.mp h)), ite_eq_right hα]

private lemma apolarAct_X_mul [DecidableEq ι] (a : ι) (G H : MvPolynomial ι K) :
    apolarAct (MvPolynomial.X a) (G * H) =
      apolarAct (MvPolynomial.X a) G * H + G * apolarAct (MvPolynomial.X a) H := by
  induction G using MvPolynomial.induction_on' with
  | monomial α c =>
    induction H using MvPolynomial.induction_on' with
    | monomial β d =>
      rw [MvPolynomial.monomial_mul_monomial, apolarAct_X_monomial, apolarAct_X_monomial,
          apolarAct_X_monomial]
      have hadd : (α + β) a = α a + β a := Finsupp.add_apply α β a
      by_cases hα : 0 < α a <;> by_cases hβ : 0 < β a
      · have hαβ : 0 < (α + β) a := by omega
        simp only [hα, hβ, hαβ, ↓reduceIte, MvPolynomial.monomial_mul_monomial]
        have hs1 : α - Finsupp.single a 1 + β = α + β - Finsupp.single a 1 := by
          ext b; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
            Finsupp.single_apply]
          split_ifs with hba
          · subst hba; omega
          · omega
        have hs2 : α + (β - Finsupp.single a 1) = α + β - Finsupp.single a 1 := by
          ext b; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
            Finsupp.single_apply]
          split_ifs with hba
          · subst hba; omega
          · omega
        rw [hs1, hs2, ← map_add (MvPolynomial.monomial _), hadd, Nat.cast_add]
        congr 1; ring
      · have hβ0 : β a = 0 := by omega
        have hαβ : 0 < (α + β) a := by omega
        simp only [hα, hβ, hαβ, ↓reduceIte, mul_zero, add_zero, MvPolynomial.monomial_mul_monomial]
        have hs1 : α - Finsupp.single a 1 + β = α + β - Finsupp.single a 1 := by
          ext b; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
            Finsupp.single_apply]
          split_ifs with hba
          · subst hba; omega
          · omega
        rw [hs1, hadd, hβ0, add_zero]
        congr 1; ring
      · have hα0 : α a = 0 := by omega
        have hαβ : 0 < (α + β) a := by omega
        simp only [hα, hβ, hαβ, ↓reduceIte, zero_mul, zero_add, MvPolynomial.monomial_mul_monomial]
        have hs2 : α + (β - Finsupp.single a 1) = α + β - Finsupp.single a 1 := by
          ext b; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
            Finsupp.single_apply]
          split_ifs with hba
          · subst hba; omega
          · omega
        rw [hs2, hadd, hα0, zero_add]
        congr 1; ring
      · have hαβ : ¬ 0 < (α + β) a := by omega
        rw [ite_eq_right hαβ, ite_eq_right hα, ite_eq_right hβ]
        simp
    | add p q ihp ihq =>
      rw [mul_add, apolarAct_add_right, ihp, ihq, apolarAct_add_right, mul_add, mul_add]
      ring
  | add p q ihp ihq =>
    rw [add_mul, apolarAct_add_right, ihp, ihq, apolarAct_add_right, add_mul, add_mul]
    ring

private lemma apolarAct_X_C [DecidableEq ι] (a : ι) (c : K) :
    apolarAct (MvPolynomial.X a) (MvPolynomial.C c) = 0 := by
  rw [← MvPolynomial.monomial_zero', apolarAct_X_monomial]
  simp

private lemma apolarAct_X_X [DecidableEq ι] (a b : ι) :
    apolarAct (MvPolynomial.X a) (MvPolynomial.X b : MvPolynomial ι K) =
      if b = a then 1 else 0 := by
  rw [X_eq_mon b, apolarAct_X_monomial]
  by_cases hba : b = a
  · subst hba
    simp only [Finsupp.single_eq_same, Nat.one_pos, ↓reduceIte, tsub_self, Nat.cast_one,
      mul_one, MvPolynomial.monomial_zero', map_one]
  · simp [Finsupp.single_eq_of_ne (Ne.symm hba), hba]

private noncomputable def linVec [Fintype ι] (u : ι → K) : MvPolynomial ι K :=
  ∑ a : ι, MvPolynomial.C (u a) * MvPolynomial.X a

private lemma linVec_isHomogeneous [Fintype ι] (u : ι → K) : (linVec u).IsHomogeneous 1 := by
  apply MvPolynomial.IsHomogeneous.sum
  intro a _
  simpa using (MvPolynomial.isHomogeneous_C ι (u a)).mul (MvPolynomial.isHomogeneous_X K a)

private lemma linVec_add [Fintype ι] (u v : ι → K) : linVec (u + v) = linVec u + linVec v := by
  simp only [linVec, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

private lemma linVec_smul [Fintype ι] (c : K) (u : ι → K) : linVec (c • u) = c • linVec u := by
  simp only [linVec, Pi.smul_apply, smul_eq_mul, map_mul, Finset.smul_sum, MvPolynomial.smul_eq_C_mul,
    mul_assoc]

private lemma eval_linVec [Fintype ι] (p u : ι → K) : MvPolynomial.eval p (linVec u) = ∑ a : ι, u a * p a := by
  simp [linVec]

private lemma apolarAct_X_linVec [Fintype ι] [DecidableEq ι] (a : ι) (p : ι → K) :
    apolarAct (MvPolynomial.X a) (linVec p) = MvPolynomial.C (p a) := by
  unfold linVec
  rw [apolarAct_sum_right]
  rw [Finset.sum_eq_single a]
  · rw [apolarAct_X_mul, apolarAct_X_C, zero_mul, zero_add, apolarAct_X_X, ite_eq_left rfl, mul_one]
  · intro b _ hba
    rw [apolarAct_X_mul, apolarAct_X_C, zero_mul, zero_add, apolarAct_X_X, ite_eq_right hba, mul_zero]
  · intro habs; exact absurd (Finset.mem_univ a) habs

private lemma apolarAct_X_linVec_sq [Fintype ι] [DecidableEq ι] (a : ι) (p : ι → K) :
    apolarAct (MvPolynomial.X a) (linVec p ^ 2) =
      MvPolynomial.C (2 * p a) * linVec p := by
  rw [pow_two, apolarAct_X_mul, apolarAct_X_linVec, map_mul, map_ofNat]
  ring

private lemma apolarAct_XX_linVec_sq [Fintype ι] [DecidableEq ι] (a b : ι) (p : ι → K) :
    apolarAct (MvPolynomial.X a * MvPolynomial.X b) (linVec p ^ 2) =
      MvPolynomial.C (2 * p a * p b) := by
  rw [apolarAct_mul_left, apolarAct_X_linVec_sq, apolarAct_X_mul, apolarAct_X_C, zero_mul,
      zero_add, apolarAct_X_linVec, ← map_mul]
  congr 1; ring

private lemma deg1_eq_single [Fintype ι] [DecidableEq ι] {α : ι →₀ ℕ}
    (h : Finsupp.weight (1 : ι → ℕ) α = 1) :
    ∃ a : ι, α = Finsupp.single a 1 := by
  rw [weight1_eq_fintype_sum] at h
  have hex : ∃ a : ι, α a ≠ 0 := by
    by_contra h0
    push Not at h0
    have hs : ∑ a : ι, α a = 0 := Finset.sum_eq_zero fun a _ => h0 a
    omega
  obtain ⟨a, ha⟩ := hex
  have ha1 : α a = 1 := by
    have hle : α a ≤ ∑ b : ι, α b := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    omega
  refine ⟨a, ?_⟩
  ext b
  by_cases hba : b = a
  · subst hba; simp [ha1]
  · rw [Finsupp.single_eq_of_ne hba]
    have hle : α a + α b ≤ ∑ c : ι, α c := by
      have hpair := Finset.sum_le_sum_of_subset_of_nonneg (f := fun c => α c)
        (Finset.subset_univ ({a, b} : Finset ι)) (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_pair (Ne.symm hba)] at hpair
      exact hpair
    omega

private lemma deg2_eq_single_add [Fintype ι] [DecidableEq ι] {α : ι →₀ ℕ}
    (h : Finsupp.weight (1 : ι → ℕ) α = 2) :
    ∃ a b : ι, α = Finsupp.single a 1 + Finsupp.single b 1 := by
  rw [weight1_eq_fintype_sum] at h
  have hex : ∃ a : ι, α a ≠ 0 := by
    by_contra h0
    push Not at h0
    have hs : ∑ a : ι, α a = 0 := Finset.sum_eq_zero fun a _ => h0 a
    omega
  obtain ⟨a, ha⟩ := hex
  have ha_pos : 1 ≤ α a := Nat.pos_of_ne_zero ha
  set β := α - Finsupp.single a 1
  have hβ1 : Finsupp.weight (1 : ι → ℕ) β = 1 := by
    rw [weight1_eq_fintype_sum]
    have hsum : ∑ c : ι, α c = (∑ c : ι, β c) + 1 := by
      have hpt : ∀ c : ι, α c = β c + (Finsupp.single a 1) c := by
        intro c
        simp only [β, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply]
        split_ifs with hca
        · subst hca; omega
        · omega
      calc ∑ c : ι, α c = ∑ c : ι, (β c + (Finsupp.single a 1) c) := Finset.sum_congr rfl fun c _ => hpt c
        _ = (∑ c : ι, β c) + ∑ c : ι, (Finsupp.single a 1) c := Finset.sum_add_distrib
        _ = (∑ c : ι, β c) + 1 := by simp [Finsupp.single_apply]
    omega
  obtain ⟨b, hb⟩ := deg1_eq_single hβ1
  refine ⟨a, b, ?_⟩
  ext c
  have hc := congrArg (fun f : ι →₀ ℕ => f c) hb
  simp only [β, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at hc ⊢
  split_ifs at hc ⊢ with h1 h2
  · subst h1; omega
  · subst h1; omega
  · omega
  · omega

private lemma constantCoeff_apolarAct_deg2_linVec_sq [Fintype ι] [DecidableEq ι] {h : MvPolynomial ι K}
    (hh : h.IsHomogeneous 2) (p : ι → K) :
    MvPolynomial.constantCoeff (apolarAct h (linVec p ^ 2)) = 2 * MvPolynomial.eval p h := by
  rw [h.as_sum, apolarAct_sum_left, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hdeg : Finsupp.weight (1 : ι → ℕ) α = 2 := hh (MvPolynomial.mem_support_iff.mp hα)
  obtain ⟨a, b, rfl⟩ := deg2_eq_single_add hdeg
  have hmon : MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b 1) (h.coeff (Finsupp.single a 1 + Finsupp.single b 1)) =
      MvPolynomial.C (h.coeff (Finsupp.single a 1 + Finsupp.single b 1)) * (MvPolynomial.X a * MvPolynomial.X b) := by
    rw [X_eq_mon a, X_eq_mon b, MvPolynomial.monomial_mul_monomial,
        ← MvPolynomial.monomial_zero', MvPolynomial.monomial_mul_monomial, zero_add, mul_one, mul_one]
  rw [hmon, ← MvPolynomial.smul_eq_C_mul, apolarAct_smul_left, constantCoeff_smul,
      apolarAct_XX_linVec_sq, MvPolynomial.constantCoeff_C, eval_smul_poly, map_mul,
      MvPolynomial.eval_X, MvPolynomial.eval_X]
  ring

private lemma exists_notMem_finset_subspaces [Infinite K] {E : Type*} [AddCommGroup E] [Module K E]
    (T : Finset (Submodule K E)) (hT : ∀ W ∈ T, W ≠ ⊤) :
    ∃ y : E, ∀ W ∈ T, y ∉ W := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert W T hWT ih =>
    have hT' : ∀ W' ∈ T, W' ≠ ⊤ := fun W' hW' => hT W' (Finset.mem_insert_of_mem hW')
    obtain ⟨x, hx⟩ := ih hT'
    by_cases hxW : x ∈ W
    · have hWne : W ≠ ⊤ := hT W (Finset.mem_insert_self W T)
      have hzex : ∃ z : E, z ∉ W := by
        by_contra hall
        push Not at hall
        exact hWne (eq_top_iff.mpr fun z _ => hall z)
      obtain ⟨z, hz⟩ := hzex
      have huniq : ∀ W' ∈ T, Set.Subsingleton {c : K | x + c • z ∈ W'} := by
        intro W' hW' c₁ hc₁ c₂ hc₂
        by_contra hne
        have hsub : (c₁ - c₂) • z ∈ W' := by
          have := W'.sub_mem hc₁ hc₂
          rwa [add_sub_add_left_eq_sub, ← sub_smul] at this
        have hz' : z ∈ W' := by
          have := W'.smul_mem (c₁ - c₂)⁻¹ hsub
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
        have hx' : x ∈ W' := by
          have := W'.sub_mem hc₁ (W'.smul_mem c₁ hz')
          rwa [add_sub_cancel_right] at this
        exact hx W' hW' hx'
      have hfin : ({0} ∪ ⋃ W' ∈ (T : Set (Submodule K E)), {c : K | x + c • z ∈ W'}).Finite := by
        apply Set.Finite.union (Set.finite_singleton 0)
        exact T.finite_toSet.biUnion fun W' hW' => (huniq W' hW').finite
      obtain ⟨c, hc⟩ := hfin.exists_notMem
      refine ⟨x + c • z, fun W' hW' => ?_⟩
      rcases Finset.mem_insert.mp hW' with rfl | hmem
      · intro hmemW
        have hcz : c • z ∈ W' := by
          have := W'.sub_mem hmemW hxW
          rwa [add_sub_cancel_left] at this
        have hc0 : c = 0 := by
          by_contra hcne
          have hzW : z ∈ W' := by
            have := W'.smul_mem c⁻¹ hcz
            rwa [smul_smul, inv_mul_cancel₀ hcne, one_smul] at this
          exact hz hzW
        exact hc (Set.mem_union_left _ (Set.mem_singleton_iff.mpr hc0))
      · intro hmemW'
        exact hc (Set.mem_union_right _ (Set.mem_biUnion hmem hmemW'))
    · refine ⟨x, fun W' hW' => ?_⟩
      rcases Finset.mem_insert.mp hW' with rfl | hmem
      · exact hxW
      · exact hx W' hmem

private lemma exists_linear_nonZeroDivisor [CharZero K] [Fintype ι] {I : Ideal (MvPolynomial ι K)}
    (hsat : IsSaturated I) :
    ∃ y₀ ∈ MvPolynomial.homogeneousSubmodule ι K 1,
      ∀ f : MvPolynomial ι K, y₀ * f ∈ I → f ∈ I := by
  classical
  let R := MvPolynomial ι K
  let Q := R ⧸ I
  have : IsNoetherianRing R := MvPolynomial.isNoetherianRing
  have : Module.Finite R Q := Module.Finite.of_surjective (Submodule.mkQ I) (Submodule.mkQ_surjective I)
  have hfin : (associatedPrimes R Q).Finite := associatedPrimes.finite R Q
  let S : Finset (Ideal R) := hfin.toFinset
  let T : Finset (Submodule K (MvPolynomial.homogeneousSubmodule ι K 1)) :=
    S.image fun P => (P.restrictScalars K).comap (MvPolynomial.homogeneousSubmodule ι K 1).subtype
  have hT : ∀ W ∈ T, W ≠ ⊤ := by
    intro W hW
    rw [Finset.mem_image] at hW
    obtain ⟨P, hPS, rfl⟩ := hW
    have hPass : IsAssociatedPrime P Q := hfin.mem_toFinset.mp hPS
    obtain ⟨hPprime, x, hPx⟩ := (Submodule.isAssociatedPrime_iff (N := (⊥ : Submodule R Q)) (I := P)).mp hPass
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hfnot : f ∉ I := by
      intro hfI
      have hx0 : Ideal.Quotient.mk I f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hfI
      have htop : P = ⊤ := by
        rw [hPx]
        ext r
        simp [Submodule.mem_colon, hx0]
      exact hPprime.ne_top htop
    intro htop
    apply hfnot
    apply hsat
    intro a
    refine ⟨1, ?_⟩
    have hXa : (⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X K a⟩ :
        MvPolynomial.homogeneousSubmodule ι K 1) ∈
        (P.restrictScalars K).comap (MvPolynomial.homogeneousSubmodule ι K 1).subtype := by
      rw [htop]; trivial
    have hXaP : MvPolynomial.X a ∈ P := hXa
    rw [hPx, Submodule.mem_colon] at hXaP
    have h0 := hXaP (Ideal.Quotient.mk I f) (Set.mem_singleton _)
    rw [Submodule.mem_bot] at h0
    have hmk : Ideal.Quotient.mk I (MvPolynomial.X a ^ 1 * f) = 0 := by
      rw [pow_one, map_mul]
      exact h0
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmk
  obtain ⟨⟨y₀, hy₀⟩, hy₀_avoid⟩ := exists_notMem_finset_subspaces T hT
  refine ⟨y₀, hy₀, fun f hmul => ?_⟩
  by_contra hfnot
  have hxne : Ideal.Quotient.mk I f ≠ 0 := fun h0 => hfnot (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hzd : y₀ ∈ {r : R | ∃ x : Q, x ≠ 0 ∧ r • x = 0} := by
    refine ⟨Ideal.Quotient.mk I f, hxne, ?_⟩
    change Ideal.Quotient.mk I y₀ * Ideal.Quotient.mk I f = 0
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmul
  rw [← biUnion_associatedPrimes_eq_zero_divisors R Q, Set.mem_iUnion₂] at hzd
  obtain ⟨P, hPass, hy₀P⟩ := hzd
  have hPS : P ∈ S := hfin.mem_toFinset.mpr hPass
  have hW : ((P.restrictScalars K).comap (MvPolynomial.homogeneousSubmodule ι K 1).subtype) ∈ T :=
    Finset.mem_image_of_mem _ hPS
  exact hy₀_avoid _ hW hy₀P

private lemma hilbertFn_le_succ [CharZero K] [Fintype ι] {I : Ideal (MvPolynomial ι K)}
    (hsat : IsSaturated I) (j : ℕ) :
    hilbertFn I j ≤ hilbertFn I (j + 1) := by
  have : FiniteDimensional K (MvPolynomial.homogeneousSubmodule ι K (j + 1)) :=
    finiteDimensional_homogeneousSubmodule (j + 1)
  obtain ⟨y₀, hy₀, hreg⟩ := exists_linear_nonZeroDivisor (K := K) (ι := ι) hsat
  let mulL : MvPolynomial.homogeneousSubmodule ι K j →ₗ[K]
      MvPolynomial.homogeneousSubmodule ι K (j + 1) :=
    { toFun := fun h => ⟨y₀ * h.1, by
        have hm := hy₀.mul h.2
        rwa [add_comm] at hm⟩
      map_add' := fun x y => Subtype.ext (mul_add y₀ x.1 y.1)
      map_smul' := fun c x => Subtype.ext (by simp) }
  let φ : (MvPolynomial.homogeneousSubmodule ι K j ⧸ idealDeg I j) →ₗ[K]
      (MvPolynomial.homogeneousSubmodule ι K (j + 1) ⧸ idealDeg I (j + 1)) :=
    Submodule.liftQ (idealDeg I j) ((Submodule.mkQ (idealDeg I (j + 1))).comp mulL) (by
      intro h hh
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact I.mul_mem_left y₀ hh)
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [LinearMap.mem_ker] at hq
    change Submodule.Quotient.mk (mulL h) = 0 at hq
    rw [Submodule.Quotient.mk_eq_zero] at hq
    rw [Submodule.Quotient.mk_eq_zero]
    exact hreg h.1 hq
  exact LinearMap.finrank_le_finrank_of_injective hφ_inj

private lemma hilbertFn_le_of_le [CharZero K] [Fintype ι] {I : Ideal (MvPolynomial ι K)}
    (hsat : IsSaturated I) {j n : ℕ} (hjn : j ≤ n) :
    hilbertFn I j ≤ hilbertFn I n := by
  induction n with
  | zero =>
    have : j = 0 := by omega
    subst this; exact le_rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hjn with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega)).trans (hilbertFn_le_succ hsat n)

private lemma hilbertFn_le_schemeLen [CharZero K] [Fintype ι] {I : Ideal (MvPolynomial ι K)}
    (hzd : IsZeroDimScheme I) (j : ℕ) :
    hilbertFn I j ≤ schemeLen I := by
  obtain ⟨hhom, hsat, L, N, hLpos, hconst⟩ := hzd
  have hlen : schemeLen I = L := (isZeroDimScheme_and_len hhom hsat hLpos hconst).2
  rw [hlen, ← hconst (max j N) (le_max_right j N)]
  exact hilbertFn_le_of_le hsat (le_max_left j N)

private lemma cactusRank_le_of {F : MvPolynomial ι K} {I₀ : Ideal (MvPolynomial ι K)} {L : ℕ}
    (hzd : IsZeroDimScheme I₀) (hap : IsApolar I₀ F) (hlen : schemeLen I₀ = L) :
    cactusRank F ≤ L :=
  Nat.sInf_le ⟨I₀, hzd, hap, hlen⟩

end DegreeSharpness

/-- Theorem 1.2: Exact degree sharpness at `d ∈ {1, 2}`. -/
theorem proof_thm_1_2_d2_sharpness
    {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (hd : d = 1 ∨ d = 2)
    (F : MvPolynomial ι K) (hFdeg : F ∈ MvPolynomial.homogeneousSubmodule ι K d) (hFne : F ≠ 0)
    (I : Ideal (MvPolynomial ι K)) (hI : IsMinimalApolar I F) :
    schemeReg I ≤ d - 1 ∧ schemeReg I < d := by
  classical
  obtain ⟨hIzd, hIap, hIlen⟩ := hI
  obtain ⟨hIhom, hIsat, LI, NI, hLIpos, hIconst⟩ := hIzd
  have hIlen_pos : 0 < schemeLen I := by
    rw [(isZeroDimScheme_and_len hIhom hIsat hLIpos hIconst).2]; exact hLIpos
  rcases hd with rfl | rfl
  · -- Case d = 1
    let c : ι → K := fun a => F.coeff (Finsupp.single a 1)
    have hca : ∃ a₀ : ι, c a₀ ≠ 0 := by
      have hex : ∃ α : ι →₀ ℕ, F.coeff α ≠ 0 := by
        by_contra h0
        push Not at h0
        apply hFne
        ext α
        rw [AddMonoidAlgebra.coeff_zero]
        exact h0 α
      obtain ⟨α, hα⟩ := hex
      obtain ⟨a₀, rfl⟩ := deg1_eq_single (hFdeg hα)
      exact ⟨a₀, hα⟩
    obtain ⟨a₀, ha₀⟩ := hca
    let I₀ : Ideal (MvPolynomial ι K) := kerGradedEval K c
    have hI₀hom : IsHomogeneousIdeal I₀ := isHomogeneousIdeal_kerGradedEval c
    have hI₀sat : IsSaturated I₀ := isSaturated_kerGradedEval c (isUnit_iff_ne_zero.mpr ha₀)
    have hI₀HF : ∀ j : ℕ, hilbertFn I₀ j = 1 := by
      intro j
      have hI₀eq : I₀ = ⨅ _ : Unit, kerGradedEval K c := by simp [I₀]
      rw [hI₀eq, hilbertFn_iInf_kerGradedEval]
      set Φ : MvPolynomial.homogeneousSubmodule ι K j →ₗ[K] (Unit → K) :=
        LinearMap.pi fun _ : Unit =>
          (evalA K c).toLinearMap.comp (MvPolynomial.homogeneousSubmodule ι K j).subtype
      have hsurj : Function.Surjective Φ := by
        intro u
        let h : MvPolynomial ι K := MvPolynomial.C (u () / c a₀ ^ j) * MvPolynomial.X a₀ ^ j
        have hh : h.IsHomogeneous j := by
          have h1 := (MvPolynomial.isHomogeneous_C ι (u () / c a₀ ^ j)).mul
            ((MvPolynomial.isHomogeneous_X K a₀).pow j)
          simpa [h] using h1
        refine ⟨⟨h, hh⟩, funext fun _ => ?_⟩
        simp only [Φ, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.coe_subtype,
          AlgHom.toLinearMap_apply, evalA, h, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self,
          RingHom.id_apply, map_pow, MvPolynomial.aeval_X]
        exact div_mul_cancel₀ (u ()) (pow_ne_zero j ha₀)
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card]
      simp
    have ⟨hI₀zd, hI₀len⟩ := isZeroDimScheme_and_len hI₀hom hI₀sat (L := 1) (N := 0) Nat.one_pos
      (fun j _ => hI₀HF j)
    have hI₀ap : IsApolar I₀ F := by
      apply isApolar_of_deg_d hI₀hom hFdeg
      intro h hh hmem
      have hev0 : MvPolynomial.eval c h = 0 := by
        have h1 := (mem_kerGradedEval_iff c h).mp hmem 1
        rw [MvPolynomial.homogeneousComponent_of_mem hh, ite_eq_left rfl] at h1
        simpa [evalA] using h1
      rw [h.as_sum, apolarAct_sum_left, map_sum]
      rw [h.as_sum, map_sum] at hev0
      rw [← hev0]
      refine Finset.sum_congr rfl fun α hα => ?_
      obtain ⟨a, rfl⟩ := deg1_eq_single (hh (MvPolynomial.mem_support_iff.mp hα))
      rw [apolarAct_monomial_left, constantCoeff_smul, constantCoeff_apolarMonomial,
          MvPolynomial.eval_monomial]
      have hsupp : (Finsupp.single a (1 : ℕ)).support = {a} := by
        ext b; simp
      rw [hsupp, Finset.prod_singleton, Finsupp.single_eq_same, Nat.factorial_one, Nat.cast_one,
          mul_one, Finsupp.prod_single_index (h := fun n e => c n ^ e) (pow_zero _), pow_one]
    have hcr1 : cactusRank F ≤ 1 := cactusRank_le_of hI₀zd hI₀ap hI₀len
    have hlen1 : schemeLen I = 1 := by omega
    have h1not : (1 : MvPolynomial ι K) ∉ I := by
      intro h1I
      have htop : I = ⊤ := Ideal.eq_top_of_isUnit_mem I h1I isUnit_one
      have h0 : hilbertFn I NI = 0 := by
        unfold hilbertFn
        have htop_deg : idealDeg I NI = ⊤ := by
          ext x; simp [idealDeg, htop]
        rw [htop_deg]
        have : Subsingleton (MvPolynomial.homogeneousSubmodule ι K NI ⧸ (⊤ : Submodule K _)) :=
          Submodule.Quotient.subsingleton_iff.mpr rfl
        exact Module.finrank_zero_of_subsingleton
      have hLI := hIconst NI le_rfl
      omega
    have hdeg0_C : ∀ {h : MvPolynomial ι K}, h.IsHomogeneous 0 → h = MvPolynomial.C (MvPolynomial.constantCoeff h) := by
      intro h hh
      ext α
      by_cases hα0 : α = 0
      · subst hα0; simp [MvPolynomial.constantCoeff_eq]
      · rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hα0)]
        by_contra hne
        have hw := hh hne
        rw [weight1_eq_fintype_sum] at hw
        apply hα0; ext a
        have hle := Finset.single_le_sum (f := fun x => α x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
    have hHF0 : hilbertFn I 0 = 1 := by
      unfold hilbertFn
      have hbot : idealDeg I 0 = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro ⟨h, hh⟩ hhI
        apply Subtype.ext
        change h = 0
        have hC : h = MvPolynomial.C (MvPolynomial.constantCoeff h) := hdeg0_C hh
        by_contra hne
        set c0 : K := MvPolynomial.constantCoeff h
        have hcne : c0 ≠ 0 := by
          intro hc0; rw [hC, hc0, map_zero] at hne; exact hne rfl
        apply h1not
        have hmem : MvPolynomial.C c0⁻¹ * h ∈ I := I.mul_mem_left _ hhI
        have h1eq : MvPolynomial.C c0⁻¹ * h = 1 := by
          rw [hC, ← map_mul, inv_mul_cancel₀ hcne, map_one]
        rwa [h1eq] at hmem
      rw [hbot]
      have heq0 : ((MvPolynomial.homogeneousSubmodule ι K 0) ⧸ (⊥ : Submodule K _)) ≃ₗ[K] K :=
        (Submodule.quotEquivOfEqBot ⊥ rfl).trans
          { toFun := fun x => MvPolynomial.constantCoeff x.1
            invFun := fun c => ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C ι c⟩
            left_inv := fun ⟨h, hh⟩ => Subtype.ext (hdeg0_C hh).symm
            right_inv := fun c => MvPolynomial.constantCoeff_C (σ := ι) c
            map_add' := fun x y => map_add _ _ _
            map_smul' := fun c x => by simp }
      rw [heq0.finrank_eq, Module.finrank_self]
    have hreg0 : schemeReg I ≤ 0 := schemeReg_le_of (by omega)
    exact ⟨hreg0, by omega⟩
  · -- Case d = 2
    let B : LinearMap.BilinForm K (ι → K) :=
      { toFun := fun u =>
          { toFun := fun v => MvPolynomial.constantCoeff (apolarAct (linVec u * linVec v) F)
            map_add' := fun v₁ v₂ => by
              rw [linVec_add, mul_add, apolarAct_add_left, map_add]
            map_smul' := fun c v => by
              rw [linVec_smul, mul_smul_comm, apolarAct_smul_left, constantCoeff_smul]
              rfl }
        map_add' := fun u₁ u₂ => by
          ext v; simp [linVec_add, add_mul, apolarAct_add_left]
        map_smul' := fun c u => by
          ext v; simp [linVec_smul, apolarAct_smul_left] }
    have hBsymm : B.IsSymm := ⟨fun u v => by
      change MvPolynomial.constantCoeff (apolarAct (linVec u * linVec v) F) =
        MvPolynomial.constantCoeff (apolarAct (linVec v * linVec u) F)
      rw [mul_comm]⟩
    obtain ⟨b, hb_ortho⟩ :=
      LinearMap.BilinForm.exists_orthogonal_basis
        (hK := invertibleOfNonzero (two_ne_zero : (2 : K) ≠ 0)) hBsymm
    let n := Module.finrank K (ι → K)
    let diag : Fin n → K := fun i => B (b i) (b i)
    let Snz := {i : Fin n // diag i ≠ 0}
    let v : Fin n → (ι → K) := fun i a => b.coord i (Pi.single a (1 : K))
    have heval_v : ∀ (i : Fin n) (u : ι → K), MvPolynomial.eval (v i) (linVec u) = b.coord i u := by
      intro i u
      rw [eval_linVec]
      have hu : u = ∑ a : ι, u a • Pi.single a (1 : K) := by
        ext a; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hu, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, smul_eq_mul]
    have heval_vb : ∀ i j : Fin n, MvPolynomial.eval (v i) (linVec (b j)) = if i = j then 1 else 0 := by
      intro i j
      rw [heval_v, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    -- Show F = ∑ i : Snz, C (diag i.1 / 2) * (linVec (v i.1)) ^ 2
    let F' : MvPolynomial ι K :=
      ∑ i : Snz, MvPolynomial.C (diag i.1 / 2) * (linVec (v i.1)) ^ 2
    have hF'_hom : F'.IsHomogeneous 2 := by
      apply MvPolynomial.IsHomogeneous.sum
      intro i _
      have h1 := (MvPolynomial.isHomogeneous_C ι (diag i.1 / 2)).mul ((linVec_isHomogeneous (v i.1)).pow 2)
      simpa using h1
    have hB_F' : ∀ u w : ι → K,
        MvPolynomial.constantCoeff (apolarAct (linVec u * linVec w) F') = B u w := by
      have hbasis : ∀ j k : Fin n,
          MvPolynomial.constantCoeff (apolarAct (linVec (b j) * linVec (b k)) F') = B (b j) (b k) := by
        intro j k
        unfold F'
        rw [apolarAct_sum_right, map_sum]
        have hterm : ∀ i : Snz,
            MvPolynomial.constantCoeff (apolarAct (linVec (b j) * linVec (b k))
              (MvPolynomial.C (diag i.1 / 2) * linVec (v i.1) ^ 2)) =
            diag i.1 * (if i.1 = j then 1 else 0) * (if i.1 = k then 1 else 0) := by
          intro i
          rw [← MvPolynomial.smul_eq_C_mul, apolarAct_smul_right, constantCoeff_smul,
              constantCoeff_apolarAct_deg2_linVec_sq
                (by simpa using (linVec_isHomogeneous (b j)).mul (linVec_isHomogeneous (b k))),
              map_mul, heval_vb, heval_vb]
          have h2 : (2 : K) ≠ 0 := two_ne_zero
          field_simp [h2]
        simp_rw [hterm]
        by_cases hjk : j = k
        · subst hjk
          by_cases hdj : diag j = 0
          · have h0 : ∀ i : Snz, diag i.1 * (if i.1 = j then (1 : K) else 0) * (if i.1 = j then 1 else 0) = 0 := by
              intro i
              have hne : i.1 ≠ j := fun h => i.2 (h ▸ hdj)
              simp [hne]
            rw [Finset.sum_eq_zero fun i _ => h0 i]; exact hdj.symm
          · rw [Finset.sum_eq_single (⟨j, hdj⟩ : Snz)]
            · simp [diag]
            · intro i _ hne
              have hne' : i.1 ≠ j := fun h => hne (Subtype.ext h)
              simp [hne']
            · intro habs; exact absurd (Finset.mem_univ _) habs
        · rw [hb_ortho hjk]
          apply Finset.sum_eq_zero; intro i _
          by_cases hij : i.1 = j
          · have hik : i.1 ≠ k := hij.symm ▸ hjk
            rw [ite_eq_right hik, mul_zero]
          · simp [hij]
      intro u w
      have hu : u = ∑ j : Fin n, b.repr u j • b j := (b.sum_repr u).symm
      have hw : w = ∑ k : Fin n, b.repr w k • b k := (b.sum_repr w).symm
      conv_lhs => rw [hu, hw]
      conv_rhs => rw [hu, hw]
      have hlin_sum : ∀ f : Fin n → K, linVec (∑ j : Fin n, f j • b j) = ∑ j : Fin n, f j • linVec (b j) := by
        intro f
        induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
        | empty => simp [linVec]
        | insert j s hj ih => rw [Finset.sum_insert hj, linVec_add, linVec_smul, ih, Finset.sum_insert hj]
      rw [hlin_sum, hlin_sum, Finset.sum_mul, apolarAct_sum_left, map_sum,
          map_sum B, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, apolarAct_sum_left, map_sum, map_smul B, LinearMap.smul_apply,
          map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, apolarAct_smul_left, apolarAct_smul_left,
          constantCoeff_smul, constantCoeff_smul, map_smul, smul_eq_mul, smul_eq_mul,
          hbasis j k]
    have hF_eq : F = F' := by
      ext α
      by_cases hα2 : Finsupp.weight (1 : ι → ℕ) α = 2
      · obtain ⟨a, a', rfl⟩ := deg2_eq_single_add hα2
        have hlin_s : ∀ c : ι, linVec (Pi.single c (1 : K)) = MvPolynomial.X c := by
          intro c; unfold linVec
          rw [Finset.sum_eq_single c (fun x _ hne => by simp [Pi.single_eq_of_ne hne])
            (fun habs => absurd (Finset.mem_univ c) habs)]
          simp
        have heq := hB_F' (Pi.single a (1 : K)) (Pi.single a' (1 : K))
        change MvPolynomial.constantCoeff (apolarAct (linVec (Pi.single a 1) * linVec (Pi.single a' 1)) F') =
          MvPolynomial.constantCoeff (apolarAct (linVec (Pi.single a 1) * linVec (Pi.single a' 1)) F) at heq
        rw [hlin_s, hlin_s] at heq
        have hmon : (MvPolynomial.X a : MvPolynomial ι K) * MvPolynomial.X a' =
            MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single a' 1) 1 := by
          rw [X_eq_mon a, X_eq_mon a', MvPolynomial.monomial_mul_monomial, mul_one]
        rw [hmon, apolarAct_monomial_left, one_smul, apolarAct_monomial_left, one_smul,
            constantCoeff_apolarMonomial, constantCoeff_apolarMonomial] at heq
        set γ : ι →₀ ℕ := Finsupp.single a 1 + Finsupp.single a' 1
        have hprod_ne : (∏ c ∈ γ.support, ((γ c).factorial : K)) ≠ 0 := by
          apply Finset.prod_ne_zero_iff.mpr
          intro c _
          exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        exact (mul_right_cancel₀ hprod_ne heq).symm
      · have h1 : F.coeff α = 0 := by by_contra hne; exact hα2 (hFdeg hne)
        have h2 : F'.coeff α = 0 := by by_contra hne; exact hα2 (hF'_hom hne)
        rw [h1, h2]
    have hSnz_pos : 0 < Fintype.card Snz := by
      by_contra h0
      have : IsEmpty Snz := Fintype.card_eq_zero_iff.mp (by omega)
      have hF0 : F = 0 := by rw [hF_eq]; exact Finset.sum_eq_zero fun i _ => isEmptyElim i
      exact hFne hF0
    -- Construct reduced apolar scheme I₀ of length card Snz
    let I₀ : Ideal (MvPolynomial ι K) := ⨅ i : Snz, kerGradedEval K (v i.1)
    have hI₀hom : IsHomogeneousIdeal I₀ :=
      isHomogeneousIdeal_iInf _ fun i => isHomogeneousIdeal_kerGradedEval _
    have hI₀sat : IsSaturated I₀ := by
      apply isSaturated_iInf
      intro i
      have hvne : ∃ a₀ : ι, v i.1 a₀ ≠ 0 := by
        by_contra h0
        push Not at h0
        have hev := heval_vb i.1 i.1
        rw [ite_eq_left rfl, eval_linVec] at hev
        have hs : ∑ a : ι, b i.1 a * v i.1 a = 0 := Finset.sum_eq_zero fun a _ => by rw [h0 a, mul_zero]
        rw [hs] at hev
        exact zero_ne_one hev
      obtain ⟨a₀, ha₀⟩ := hvne
      exact isSaturated_kerGradedEval (v i.1) (isUnit_iff_ne_zero.mpr ha₀)
    have hI₀HF : ∀ j : ℕ, 1 ≤ j → hilbertFn I₀ j = Fintype.card Snz := by
      intro j hj
      rw [hilbertFn_iInf_kerGradedEval]
      set Φ : MvPolynomial.homogeneousSubmodule ι K j →ₗ[K] (Snz → K) :=
        LinearMap.pi fun i : Snz =>
          (evalA K (v i.1)).toLinearMap.comp (MvPolynomial.homogeneousSubmodule ι K j).subtype
      have hsurj : Function.Surjective Φ := by
        intro u
        let h : MvPolynomial ι K := ∑ i : Snz, MvPolynomial.C (u i) * (linVec (b i.1)) ^ j
        have hh : h.IsHomogeneous j := by
          apply MvPolynomial.IsHomogeneous.sum; intro i _
          have h1 := (MvPolynomial.isHomogeneous_C ι (u i)).mul ((linVec_isHomogeneous (b i.1)).pow j)
          simpa using h1
        refine ⟨⟨h, hh⟩, funext fun k => ?_⟩
        simp only [Φ, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.coe_subtype,
          AlgHom.toLinearMap_apply, evalA, h, map_sum, map_mul, MvPolynomial.aeval_C,
          Algebra.algebraMap_self, RingHom.id_apply, map_pow]
        rw [Finset.sum_eq_single k]
        · have hev : MvPolynomial.aeval (v k.1) (linVec (b k.1)) = 1 := by
            simpa [MvPolynomial.aeval_def] using (heval_vb k.1 k.1).trans (ite_eq_left rfl)
          rw [hev, one_pow, mul_one]
        · intro i _ hne
          have hne' : k.1 ≠ i.1 := fun heq => hne (Subtype.ext heq.symm)
          have hev : MvPolynomial.aeval (v k.1) (linVec (b i.1)) = 0 := by
            simpa [MvPolynomial.aeval_def] using (heval_vb k.1 i.1).trans (ite_eq_right hne')
          rw [hev, zero_pow (by omega), mul_zero]
        · intro habs; exact absurd (Finset.mem_univ k) habs
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card]
    have ⟨hI₀zd, hI₀len⟩ := isZeroDimScheme_and_len hI₀hom hI₀sat hSnz_pos hI₀HF
    have hI₀ap : IsApolar I₀ F := by
      rw [hF_eq]
      apply isApolar_iInf_sum
      intro i
      apply isApolar_of_deg_d (isHomogeneousIdeal_kerGradedEval (v i.1))
        (by simpa using (MvPolynomial.isHomogeneous_C ι (diag i.1 / 2)).mul ((linVec_isHomogeneous (v i.1)).pow 2))
      intro h hh hmem
      have hev0 : MvPolynomial.eval (v i.1) h = 0 := by
        have h1 := (mem_kerGradedEval_iff (v i.1) h).mp hmem 2
        rw [MvPolynomial.homogeneousComponent_of_mem hh, ite_eq_left rfl] at h1
        simpa [evalA] using h1
      rw [← MvPolynomial.smul_eq_C_mul, apolarAct_smul_right, constantCoeff_smul,
          constantCoeff_apolarAct_deg2_linVec_sq hh, hev0, mul_zero, mul_zero]
    have hcr_le : cactusRank F ≤ Fintype.card Snz := cactusRank_le_of hI₀zd hI₀ap hI₀len
    -- Lower bound: Fintype.card Snz ≤ hilbertFn I 1
    let Ψ : MvPolynomial.homogeneousSubmodule ι K 1 →ₗ[K] (Snz → K) :=
      { toFun := fun h i => MvPolynomial.constantCoeff (apolarAct (h.1 * linVec (b i.1)) F)
        map_add' := fun x y => funext fun i => by simp [add_mul, apolarAct_add_left]
        map_smul' := fun c x => funext fun i => by
          simp [apolarAct_smul_left] }
    have hΨ_ker : idealDeg I 1 ≤ LinearMap.ker Ψ := by
      intro h hh
      rw [LinearMap.mem_ker]
      funext i
      have hmulI : h.1 * linVec (b i.1) ∈ I := I.mul_mem_right _ hh
      simp [Ψ, hIap _ hmulI]
    have hΨ_surj : Function.Surjective Ψ := by
      intro u
      let h : MvPolynomial ι K := ∑ i : Snz, MvPolynomial.C (u i / diag i.1) * linVec (b i.1)
      have hh : h.IsHomogeneous 1 := by
        apply MvPolynomial.IsHomogeneous.sum; intro i _
        simpa using (MvPolynomial.isHomogeneous_C ι (u i / diag i.1)).mul (linVec_isHomogeneous (b i.1))
      refine ⟨⟨h, hh⟩, funext fun j => ?_⟩
      simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, h, Finset.sum_mul, apolarAct_sum_left, map_sum]
      rw [Finset.sum_eq_single j]
      · rw [← MvPolynomial.smul_eq_C_mul, smul_mul_assoc, apolarAct_smul_left, constantCoeff_smul]
        exact div_mul_cancel₀ (u j) j.2
      · intro i _ hne
        have hne' : i.1 ≠ j.1 := fun heq => hne (Subtype.ext heq)
        rw [← MvPolynomial.smul_eq_C_mul, smul_mul_assoc, apolarAct_smul_left, constantCoeff_smul]
        change (u i / diag i.1) * B (b i.1) (b j.1) = 0
        rw [hb_ortho hne', mul_zero]
      · intro habs; exact absurd (Finset.mem_univ j) habs
    have hcard_le : Fintype.card Snz ≤ hilbertFn I 1 := by
      have : FiniteDimensional K (MvPolynomial.homogeneousSubmodule ι K 1) :=
        finiteDimensional_homogeneousSubmodule 1
      let φ := Submodule.liftQ (idealDeg I 1) Ψ hΨ_ker
      have hφ_surj : Function.Surjective φ := fun u => by
        obtain ⟨x, hx⟩ := hΨ_surj u
        exact ⟨Submodule.Quotient.mk x, hx⟩
      have hq := Submodule.finrank_quotient_add_finrank (LinearMap.ker φ)
      rw [(φ.quotKerEquivOfSurjective hφ_surj).finrank_eq, Module.finrank_fintype_fun_eq_card] at hq
      unfold hilbertFn
      omega
    have hHF1_le : hilbertFn I 1 ≤ schemeLen I := hilbertFn_le_schemeLen ⟨hIhom, hIsat, LI, NI, hLIpos, hIconst⟩ 1
    have hHF1_eq : hilbertFn I 1 = schemeLen I := by omega
    have hreg1 : schemeReg I ≤ 1 := schemeReg_le_of hHF1_eq
    exact ⟨hreg1, by omega⟩

/-! ### Section 7: Theorem 1.3 (`m = 2, d = 3` Collapse onto Four Collinear Points) -/

section M2Collapse

variable {K : Type u} [Field K]

private lemma lagrange4_identities {t : Fin 4 → K} (ht : Function.Injective t) :
    let lam : Fin 4 → K := fun r => (∏ j ∈ Finset.univ.erase r, (t r - t j))⁻¹
    let S : K := ∑ r : Fin 4, t r
    (∀ r : Fin 4, lam r ≠ 0) ∧
    (∑ r : Fin 4, lam r = 0) ∧
    (∑ r : Fin 4, lam r * t r = 0) ∧
    (∑ r : Fin 4, lam r * t r ^ 2 = 0) ∧
    (∑ r : Fin 4, lam r * t r ^ 3 = 1) ∧
    (∑ r : Fin 4, lam r * t r ^ 4 = S) := by
  intro lam S
  have hne : ∀ i j : Fin 4, i ≠ j → t i - t j ≠ 0 := fun i j hij => sub_ne_zero.mpr (ht.ne hij)
  have h01 : t 0 - t 1 ≠ 0 := hne 0 1 (by decide)
  have h02 : t 0 - t 2 ≠ 0 := hne 0 2 (by decide)
  have h03 : t 0 - t 3 ≠ 0 := hne 0 3 (by decide)
  have h10 : t 1 - t 0 ≠ 0 := hne 1 0 (by decide)
  have h12 : t 1 - t 2 ≠ 0 := hne 1 2 (by decide)
  have h13 : t 1 - t 3 ≠ 0 := hne 1 3 (by decide)
  have h20 : t 2 - t 0 ≠ 0 := hne 2 0 (by decide)
  have h21 : t 2 - t 1 ≠ 0 := hne 2 1 (by decide)
  have h23 : t 2 - t 3 ≠ 0 := hne 2 3 (by decide)
  have h30 : t 3 - t 0 ≠ 0 := hne 3 0 (by decide)
  have h31 : t 3 - t 1 ≠ 0 := hne 3 1 (by decide)
  have h32 : t 3 - t 2 ≠ 0 := hne 3 2 (by decide)
  have hlam0 : lam 0 = ((t 0 - t 1) * (t 0 - t 2) * (t 0 - t 3))⁻¹ := by
    simp only [lam]
    have hs : (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
    rw [hs, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    ring
  have hlam1 : lam 1 = ((t 1 - t 0) * (t 1 - t 2) * (t 1 - t 3))⁻¹ := by
    simp only [lam]
    have hs : (Finset.univ : Finset (Fin 4)).erase 1 = {0, 2, 3} := by decide
    rw [hs, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    ring
  have hlam2 : lam 2 = ((t 2 - t 0) * (t 2 - t 1) * (t 2 - t 3))⁻¹ := by
    simp only [lam]
    have hs : (Finset.univ : Finset (Fin 4)).erase 2 = {0, 1, 3} := by decide
    rw [hs, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    ring
  have hlam3 : lam 3 = ((t 3 - t 0) * (t 3 - t 1) * (t 3 - t 2))⁻¹ := by
    simp only [lam]
    have hs : (Finset.univ : Finset (Fin 4)).erase 3 = {0, 1, 2} := by decide
    rw [hs, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    fin_cases r
    · change lam 0 ≠ 0; rw [hlam0]; exact inv_ne_zero (mul_ne_zero (mul_ne_zero h01 h02) h03)
    · change lam 1 ≠ 0; rw [hlam1]; exact inv_ne_zero (mul_ne_zero (mul_ne_zero h10 h12) h13)
    · change lam 2 ≠ 0; rw [hlam2]; exact inv_ne_zero (mul_ne_zero (mul_ne_zero h20 h21) h23)
    · change lam 3 ≠ 0; rw [hlam3]; exact inv_ne_zero (mul_ne_zero (mul_ne_zero h30 h31) h32)
  · rw [Fin.sum_univ_four, hlam0, hlam1, hlam2, hlam3]
    field_simp [h01, h02, h03, h10, h12, h13, h20, h21, h23, h30, h31, h32]; ring
  · rw [Fin.sum_univ_four, hlam0, hlam1, hlam2, hlam3]
    field_simp [h01, h02, h03, h10, h12, h13, h20, h21, h23, h30, h31, h32]; ring
  · rw [Fin.sum_univ_four, hlam0, hlam1, hlam2, hlam3]
    field_simp [h01, h02, h03, h10, h12, h13, h20, h21, h23, h30, h31, h32]; ring
  · rw [Fin.sum_univ_four, hlam0, hlam1, hlam2, hlam3]
    field_simp [h01, h02, h03, h10, h12, h13, h20, h21, h23, h30, h31, h32]; ring
  · dsimp only [S]
    rw [Fin.sum_univ_four, Fin.sum_univ_four, hlam0, hlam1, hlam2, hlam3]
    field_simp [h01, h02, h03, h10, h12, h13, h20, h21, h23, h30, h31, h32]; ring

private lemma deg3_eq_triple {ι : Type v} [Fintype ι] [DecidableEq ι] {α : ι →₀ ℕ}
    (h : Finsupp.weight (1 : ι → ℕ) α = 3) :
    ∃ a b c : ι, α = Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1 := by
  rw [weight1_eq_fintype_sum] at h
  have hex : ∃ a : ι, α a ≠ 0 := by
    by_contra h0
    push Not at h0
    have hs : ∑ a : ι, α a = 0 := Finset.sum_eq_zero fun a _ => h0 a
    omega
  obtain ⟨a, ha⟩ := hex
  have ha_pos : 1 ≤ α a := Nat.pos_of_ne_zero ha
  set β := α - Finsupp.single a 1
  have hβ2 : Finsupp.weight (1 : ι → ℕ) β = 2 := by
    rw [weight1_eq_fintype_sum]
    have hsum : ∑ x : ι, α x = (∑ x : ι, β x) + 1 := by
      have hpt : ∀ x : ι, α x = β x + (Finsupp.single a 1) x := by
        intro x
        simp only [β, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply]
        split_ifs with hxa
        · subst hxa; omega
        · omega
      calc ∑ x : ι, α x = ∑ x : ι, (β x + (Finsupp.single a 1) x) := Finset.sum_congr rfl fun x _ => hpt x
        _ = (∑ x : ι, β x) + ∑ x : ι, (Finsupp.single a 1) x := Finset.sum_add_distrib
        _ = (∑ x : ι, β x) + 1 := by simp [Finsupp.single_apply]
    omega
  obtain ⟨b, c, hbc⟩ := deg2_eq_single_add hβ2
  refine ⟨a, b, c, ?_⟩
  ext x
  have hx := congrArg (fun f : ι →₀ ℕ => f x) hbc
  simp only [β, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at hx ⊢
  split_ifs at hx ⊢ with h1 h2 h3
  · subst h1; omega
  · subst h1; omega
  · subst h1; omega
  · subst h1; omega
  · omega
  · omega
  · omega
  · omega

private lemma constantCoeff_apolarAct_gorAlg_deg3 {k : ℕ} {α : Type*} [Fintype α]
    (c : Fin 2 → K) (u : Fin k × Fin 2 → α → K)
    (h : MvPolynomial (VarIdx k 2) K) (hh : h.IsHomogeneous 3) :
    let f : VarIdx k 2 → GorAlg K α := fun v => match v with
      | Sum.inl j => ⟨c j, 0, 0⟩
      | Sum.inr p => ⟨0, u p, 0⟩
    let F : MvPolynomial (VarIdx k 2) K :=
      linForm (k := k) (m := 2) c *
        ∑ idx : α, (∑ p : Fin k × Fin 2, MvPolynomial.C (u p idx) * MvPolynomial.X (Sum.inr p)) ^ 2
    MvPolynomial.constantCoeff (apolarAct h F) = 2 * (evalA K f h).c2 := by
  intro f F
  have htriple : ∀ v₁ v₂ v₃ : VarIdx k 2,
      MvPolynomial.constantCoeff (apolarAct (MvPolynomial.X v₁ * MvPolynomial.X v₂ * MvPolynomial.X v₃) F) =
        2 * (f v₁ * f v₂ * f v₃).c2 := by
    have hX_lin : ∀ (v : VarIdx k 2),
        apolarAct (MvPolynomial.X v) (linForm (k := k) (m := 2) c) =
          match v with | Sum.inl j => MvPolynomial.C (c j) | Sum.inr _ => 0 := by
      intro v
      unfold linForm
      rw [apolarAct_add_right, apolarAct_X_mul, apolarAct_X_C, zero_mul, zero_add,
          apolarAct_X_mul, apolarAct_X_C, zero_mul, zero_add, apolarAct_X_X, apolarAct_X_X]
      cases v with
      | inl j => fin_cases j <;> simp
      | inr p => simp
    have hX_Q : ∀ (v : VarIdx k 2) (idx : α),
        apolarAct (MvPolynomial.X v)
          (∑ p : Fin k × Fin 2, MvPolynomial.C (u p idx) * MvPolynomial.X (Sum.inr p)) =
          match v with | Sum.inl _ => 0 | Sum.inr p => MvPolynomial.C (u p idx) := by
      intro v idx
      rw [apolarAct_sum_right]
      cases v with
      | inl j =>
        apply Finset.sum_eq_zero; intro p _
        rw [apolarAct_X_mul, apolarAct_X_C, zero_mul, zero_add, apolarAct_X_X]
        simp
      | inr p =>
        rw [Finset.sum_eq_single p]
        · rw [apolarAct_X_mul, apolarAct_X_C, zero_mul, zero_add, apolarAct_X_X, ite_eq_left rfl, mul_one]
        · intro q _ hne
          rw [apolarAct_X_mul, apolarAct_X_C, zero_mul, zero_add, apolarAct_X_X,
              ite_eq_right (fun h => hne (Sum.inr.inj h)), mul_zero]
        · intro habs; exact absurd (Finset.mem_univ p) habs
    have hX_Qsum_inl : ∀ j : Fin 2,
        apolarAct (MvPolynomial.X (Sum.inl j : VarIdx k 2))
          (∑ idx : α, (∑ p : Fin k × Fin 2, MvPolynomial.C (u p idx) * MvPolynomial.X (Sum.inr p)) ^ 2) = 0 := by
      intro j
      rw [apolarAct_sum_right]
      apply Finset.sum_eq_zero; intro idx _
      rw [pow_two, apolarAct_X_mul, hX_Q (Sum.inl j) idx, zero_mul, mul_zero, add_zero]
    have hX_F_inl : ∀ j : Fin 2,
        apolarAct (MvPolynomial.X (Sum.inl j : VarIdx k 2)) F =
          MvPolynomial.C (c j) *
            ∑ idx : α, (∑ p : Fin k × Fin 2, MvPolynomial.C (u p idx) * MvPolynomial.X (Sum.inr p)) ^ 2 := by
      intro j
      dsimp only [F]
      rw [apolarAct_X_mul, hX_lin (Sum.inl j), hX_Qsum_inl j, mul_zero, add_zero]
    have hXX_Qsum_inr : ∀ p₁ p₂ : Fin k × Fin 2,
        apolarAct (MvPolynomial.X (Sum.inr p₁ : VarIdx k 2) * MvPolynomial.X (Sum.inr p₂))
          (∑ idx : α, (∑ p : Fin k × Fin 2, MvPolynomial.C (u p idx) * MvPolynomial.X (Sum.inr p)) ^ 2) =
          MvPolynomial.C (2 * ∑ idx : α, u p₁ idx * u p₂ idx) := by
      intro p₁ p₂
      rw [apolarAct_mul_left, apolarAct_sum_right, apolarAct_sum_right]
      have hterm : ∀ idx : α,
          apolarAct (MvPolynomial.X (Sum.inr p₁ : VarIdx k 2))
            (apolarAct (MvPolynomial.X (Sum.inr p₂))
              ((∑ p : Fin k × Fin 2, MvPolynomial.C (u p idx) * MvPolynomial.X (Sum.inr p)) ^ 2)) =
            MvPolynomial.C (2 * (u p₁ idx * u p₂ idx)) := by
        intro idx
        set Lq : MvPolynomial (VarIdx k 2) K :=
          ∑ p : Fin k × Fin 2, MvPolynomial.C (u p idx) * MvPolynomial.X (Sum.inr p)
        rw [pow_two, apolarAct_X_mul, hX_Q (Sum.inr p₂) idx]
        have heq : (MvPolynomial.C (u p₂ idx) : MvPolynomial (VarIdx k 2) K) * Lq +
            Lq * MvPolynomial.C (u p₂ idx) =
            MvPolynomial.C (2 * u p₂ idx) * Lq := by
          rw [map_mul, map_ofNat]; ring
        rw [heq, apolarAct_X_mul, apolarAct_X_C, zero_mul, zero_add, hX_Q (Sum.inr p₁) idx, ← map_mul]
        congr 1; ring
      simp_rw [hterm, ← map_sum, ← Finset.mul_sum]
    have hcase_1inl : ∀ (j : Fin 2) (p₁ p₂ : Fin k × Fin 2),
        MvPolynomial.constantCoeff (apolarAct
          (MvPolynomial.X (Sum.inl j : VarIdx k 2) * MvPolynomial.X (Sum.inr p₁) * MvPolynomial.X (Sum.inr p₂)) F) =
          2 * (f (Sum.inl j) * f (Sum.inr p₁) * f (Sum.inr p₂)).c2 := by
      intro j p₁ p₂
      have hcomm : (MvPolynomial.X (Sum.inl j : VarIdx k 2) : MvPolynomial (VarIdx k 2) K) *
          MvPolynomial.X (Sum.inr p₁) * MvPolynomial.X (Sum.inr p₂) =
          (MvPolynomial.X (Sum.inr p₁) * MvPolynomial.X (Sum.inr p₂)) * MvPolynomial.X (Sum.inl j) := by ring
      rw [hcomm, apolarAct_mul_left, hX_F_inl j, ← MvPolynomial.smul_eq_C_mul, apolarAct_smul_right,
          hXX_Qsum_inr p₁ p₂, constantCoeff_smul, MvPolynomial.constantCoeff_C]
      simp only [f, GorAlg.mul_c0, GorAlg.mul_c1, GorAlg.mul_c2, Pi.zero_apply, zero_mul, mul_zero,
        add_zero, zero_add]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      ring
    have hcase_2inl : ∀ (j₁ j₂ : Fin 2) (v₃ : VarIdx k 2),
        MvPolynomial.constantCoeff (apolarAct
          (MvPolynomial.X (Sum.inl j₁ : VarIdx k 2) * MvPolynomial.X (Sum.inl j₂) * MvPolynomial.X v₃) F) = 0 := by
      intro j₁ j₂ v₃
      have hcomm : (MvPolynomial.X (Sum.inl j₁ : VarIdx k 2) : MvPolynomial (VarIdx k 2) K) *
          MvPolynomial.X (Sum.inl j₂) * MvPolynomial.X v₃ =
          MvPolynomial.X v₃ * (MvPolynomial.X (Sum.inl j₁) * MvPolynomial.X (Sum.inl j₂)) := by ring
      rw [hcomm, apolarAct_mul_left, apolarAct_mul_left, hX_F_inl j₂,
          apolarAct_X_mul, apolarAct_X_C, zero_mul, zero_add, hX_Qsum_inl j₁, mul_zero,
          apolarAct_zero_right, map_zero]
    have hcase_3inr : ∀ p₁ p₂ p₃ : Fin k × Fin 2,
        MvPolynomial.constantCoeff (apolarAct
          (MvPolynomial.X (Sum.inr p₁ : VarIdx k 2) * MvPolynomial.X (Sum.inr p₂) * MvPolynomial.X (Sum.inr p₃)) F) = 0 := by
      intro p₁ p₂ p₃
      have hX_F_inr : ∀ p : Fin k × Fin 2,
          apolarAct (MvPolynomial.X (Sum.inr p : VarIdx k 2)) F =
            linForm (k := k) (m := 2) c *
              apolarAct (MvPolynomial.X (Sum.inr p))
                (∑ idx : α, (∑ q : Fin k × Fin 2, MvPolynomial.C (u q idx) * MvPolynomial.X (Sum.inr q)) ^ 2) := by
        intro p; dsimp only [F]
        rw [apolarAct_X_mul, hX_lin (Sum.inr p), zero_mul, zero_add]
      have h2 : apolarAct (MvPolynomial.X (Sum.inr p₂ : VarIdx k 2) * MvPolynomial.X (Sum.inr p₃)) F =
          linForm (k := k) (m := 2) c * MvPolynomial.C (2 * ∑ idx : α, u p₂ idx * u p₃ idx) := by
        rw [apolarAct_mul_left, hX_F_inr p₃, apolarAct_X_mul, hX_lin (Sum.inr p₂), zero_mul,
            zero_add, ← apolarAct_mul_left, hXX_Qsum_inr p₂ p₃]
      rw [mul_assoc, apolarAct_mul_left, h2, apolarAct_X_mul, hX_lin (Sum.inr p₁), zero_mul,
          zero_add, apolarAct_X_C, mul_zero, map_zero]
    intro v₁ v₂ v₃
    cases v₁ with
    | inl j₁ =>
      cases v₂ with
      | inl j₂ =>
        rw [hcase_2inl j₁ j₂ v₃]
        cases v₃ <;> simp [f, GorAlg.mul_c0, GorAlg.mul_c1, GorAlg.mul_c2]
      | inr p₂ =>
        cases v₃ with
        | inl j₃ =>
          have hsw : (MvPolynomial.X (Sum.inl j₁ : VarIdx k 2) : MvPolynomial (VarIdx k 2) K) *
              MvPolynomial.X (Sum.inr p₂) * MvPolynomial.X (Sum.inl j₃) =
              MvPolynomial.X (Sum.inl j₁) * MvPolynomial.X (Sum.inl j₃) * MvPolynomial.X (Sum.inr p₂) := by ring
          rw [hsw, hcase_2inl j₁ j₃ (Sum.inr p₂)]
          simp [f, GorAlg.mul_c0, GorAlg.mul_c1, GorAlg.mul_c2]
        | inr p₃ => exact hcase_1inl j₁ p₂ p₃
    | inr p₁ =>
      cases v₂ with
      | inl j₂ =>
        cases v₃ with
        | inl j₃ =>
          have hsw : (MvPolynomial.X (Sum.inr p₁ : VarIdx k 2) : MvPolynomial (VarIdx k 2) K) *
              MvPolynomial.X (Sum.inl j₂) * MvPolynomial.X (Sum.inl j₃) =
              MvPolynomial.X (Sum.inl j₂) * MvPolynomial.X (Sum.inl j₃) * MvPolynomial.X (Sum.inr p₁) := by ring
          rw [hsw, hcase_2inl j₂ j₃ (Sum.inr p₁)]
          simp [f, GorAlg.mul_c0, GorAlg.mul_c1, GorAlg.mul_c2]
        | inr p₃ =>
          have hsw : (MvPolynomial.X (Sum.inr p₁ : VarIdx k 2) : MvPolynomial (VarIdx k 2) K) *
              MvPolynomial.X (Sum.inl j₂) * MvPolynomial.X (Sum.inr p₃) =
              MvPolynomial.X (Sum.inl j₂) * MvPolynomial.X (Sum.inr p₁) * MvPolynomial.X (Sum.inr p₃) := by ring
          have hsw2 : f (Sum.inr p₁) * f (Sum.inl j₂) * f (Sum.inr p₃) =
              f (Sum.inl j₂) * f (Sum.inr p₁) * f (Sum.inr p₃) := by ring
          rw [hsw, hsw2]; exact hcase_1inl j₂ p₁ p₃
      | inr p₂ =>
        cases v₃ with
        | inl j₃ =>
          have hsw : (MvPolynomial.X (Sum.inr p₁ : VarIdx k 2) : MvPolynomial (VarIdx k 2) K) *
              MvPolynomial.X (Sum.inr p₂) * MvPolynomial.X (Sum.inl j₃) =
              MvPolynomial.X (Sum.inl j₃) * MvPolynomial.X (Sum.inr p₁) * MvPolynomial.X (Sum.inr p₂) := by ring
          have hsw2 : f (Sum.inr p₁) * f (Sum.inr p₂) * f (Sum.inl j₃) =
              f (Sum.inl j₃) * f (Sum.inr p₁) * f (Sum.inr p₂) := by ring
          rw [hsw, hsw2]; exact hcase_1inl j₃ p₁ p₂
        | inr p₃ =>
          rw [hcase_3inr p₁ p₂ p₃]
          simp [f, GorAlg.mul_c0, GorAlg.mul_c1, GorAlg.mul_c2]
  rw [h.as_sum, apolarAct_sum_left, map_sum, map_sum, GorAlg.sum_c2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  obtain ⟨v₁, v₂, v₃, rfl⟩ := deg3_eq_triple (hh (MvPolynomial.mem_support_iff.mp hβ))
  have hmon : MvPolynomial.monomial (Finsupp.single v₁ 1 + Finsupp.single v₂ 1 + Finsupp.single v₃ 1)
      (h.coeff (Finsupp.single v₁ 1 + Finsupp.single v₂ 1 + Finsupp.single v₃ 1)) =
      MvPolynomial.C (h.coeff (Finsupp.single v₁ 1 + Finsupp.single v₂ 1 + Finsupp.single v₃ 1)) *
        (MvPolynomial.X v₁ * MvPolynomial.X v₂ * MvPolynomial.X v₃) := by
    rw [X_eq_mon v₁, X_eq_mon v₂, X_eq_mon v₃,
        MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
        ← MvPolynomial.monomial_zero', MvPolynomial.monomial_mul_monomial, zero_add,
        mul_one, mul_one, mul_one]
  rw [hmon, ← MvPolynomial.smul_eq_C_mul, apolarAct_smul_left, constantCoeff_smul, map_smul,
      htriple v₁ v₂ v₃, Algebra.smul_def]
  simp only [evalA, map_mul, MvPolynomial.aeval_X, GorAlg.mul_c2, GorAlg.algMap_c0,
    GorAlg.algMap_c1, GorAlg.algMap_c2, zero_mul, mul_zero, add_zero, Finset.sum_const_zero]
  ring

private lemma eval_smul_of_isHomogeneous {ι : Type v} [Fintype ι] {j : ℕ}
    {h : MvPolynomial ι K} (hh : h.IsHomogeneous j) (c : K) (v : ι → K) :
    MvPolynomial.eval (c • v) h = c ^ j * MvPolynomial.eval v h := by
  rw [h.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hdeg : Finsupp.weight (1 : ι → ℕ) α = j := hh (MvPolynomial.mem_support_iff.mp hα)
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, weight1_eq_sum] at *
  have hprod : (Finsupp.prod α fun a n => (c * v a) ^ n) =
      c ^ (α.sum fun _ n => n) * Finsupp.prod α fun a n => v a ^ n := by
    simp only [Finsupp.prod, Finsupp.sum]
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => mul_pow c (v a) (α a)
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hprod, hdeg]
  ring

end M2Collapse

/-- Theorem 1.3: Failure of length-`4k` support-forcing and `3`-regular collapse at `m = 2, d = 3`. -/
theorem proof_thm_1_3_m2_collapse
    {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {k : ℕ} (hk : 5 ≤ k)
    (L : Fin k → Fin 2 → K) (hL : PairwiseNonProp L) :
    ∃ I : Ideal (MvPolynomial (VarIdx k 2) K),
      IsZeroDimScheme I ∧
      IsApolar I (formF (m := 2) 3 L) ∧
      schemeLen I = 4 * k ∧
      schemeReg I ≤ 3 ∧
      (∀ v, InSupport I v ↔
        ∃ r : Fin k, r.val < 4 ∧ ∃ c : K, c ≠ 0 ∧ v = c • pointVec (L r)) := by
  classical
  -- Step 1: Square root of -1
  obtain ⟨i_im, hi_im⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by norm_num : 0 < 2)
  have hi_im_ne : i_im ≠ 0 := by
    intro h0; rw [h0] at hi_im; norm_num at hi_im
  -- Step 2: Index types
  let r4k : Fin 4 → Fin k := fun r => ⟨r.val, by omega⟩
  have hr4k_inj : Function.Injective r4k := fun r₁ r₂ h =>
    Fin.ext (congrArg (Fin.val (n := k)) h)
  let TailIdx := {s : Fin k // 4 ≤ s.val}
  let IdxM := Fin 2 ⊕ TailIdx
  have hcard_tail : Fintype.card TailIdx = k - 4 := by
    let e : TailIdx ≃ Fin (k - 4) :=
      { toFun := fun s => ⟨s.1.val - 4, by omega⟩
        invFun := fun n => ⟨⟨n.val + 4, by omega⟩, by simp⟩
        left_inv := fun s => Subtype.ext (Fin.ext (by dsimp; omega))
        right_inv := fun n => Fin.ext (by dsimp; omega) }
    rw [Fintype.card_congr e, Fintype.card_fin]
  have hcard_IdxM : Fintype.card IdxM = k - 2 := by
    rw [Fintype.card_sum, Fintype.card_fin, hcard_tail]; omega
  -- Step 3: For each tail index s ≥ 4, construct complementary M_s, Cramer coords (c, d),
  -- square roots t_{s,r}, Lagrange weights lam_{s,r}, orthogonalizer P₀, and (a_{s,r}, b_{s,r}).
  let Ms : TailIdx → Fin 2 → K := fun s j =>
    if L s.1 0 ≠ 0 then (if j = 0 then 0 else 1) else (if j = 0 then 1 else 0)
  let dets : TailIdx → K := fun s => L s.1 0 * Ms s 1 - L s.1 1 * Ms s 0
  have hdets_ne : ∀ s : TailIdx, dets s ≠ 0 := by
    intro s
    by_cases h0 : L s.1 0 = 0
    · have h1 : L s.1 1 ≠ 0 := by
        intro h1; apply hL.1 s.1; funext j; fin_cases j <;> assumption
      simp [dets, Ms, h0, h1]
    · simp [dets, Ms, h0]
  let cs : TailIdx → Fin 4 → K := fun s r =>
    (L (r4k r) 0 * Ms s 1 - L (r4k r) 1 * Ms s 0) / dets s
  let ds : TailIdx → Fin 4 → K := fun s r =>
    (L s.1 0 * L (r4k r) 1 - L s.1 1 * L (r4k r) 0) / dets s
  have hL_decomp : ∀ (s : TailIdx) (r : Fin 4) (j : Fin 2),
      L (r4k r) j = cs s r * L s.1 j + ds s r * Ms s j := by
    intro s r j
    have hd := hdets_ne s
    fin_cases j
    · change L (r4k r) 0 = cs s r * L s.1 0 + ds s r * Ms s 0
      dsimp only [cs, ds, dets] at hd ⊢
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd]; ring
    · change L (r4k r) 1 = cs s r * L s.1 1 + ds s r * Ms s 1
      dsimp only [cs, ds, dets] at hd ⊢
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd]; ring
  have hlin_decomp : ∀ (s : TailIdx) (r : Fin 4),
      linForm (k := k) (m := 2) (L (r4k r)) =
        MvPolynomial.C (cs s r) * linForm (k := k) (m := 2) (L s.1) +
        MvPolynomial.C (ds s r) * linForm (k := k) (m := 2) (Ms s) := by
    intro s r
    simp only [linForm, hL_decomp s r 0, hL_decomp s r 1, map_add, map_mul]
    ring
  have hds_ne : ∀ (s : TailIdx) (r : Fin 4), ds s r ≠ 0 := by
    intro s r h0
    have hne : r4k r ≠ s.1 := by
      intro heq
      have hv := congrArg Fin.val heq
      have hs := s.2
      dsimp only [r4k] at hv
      omega
    apply hL.2 (r4k r) s.1 hne (cs s r)
    funext j
    rw [hL_decomp s r j, h0, zero_mul, add_zero]
    rfl
  let ws : TailIdx → Fin 4 → K := fun s r => cs s r / ds s r
  have hws_inj : ∀ s : TailIdx, Function.Injective (ws s) := by
    intro s r₁ r₂ heq
    by_contra hne
    have hne' : r4k r₁ ≠ r4k r₂ := hr4k_inj.ne hne
    apply hL.2 (r4k r₁) (r4k r₂) hne' (ds s r₁ / ds s r₂)
    funext j
    have hd1 := hds_ne s r₁
    have hd2 := hds_ne s r₂
    have hcw : cs s r₁ * ds s r₂ = cs s r₂ * ds s r₁ := by
      dsimp only [ws] at heq
      field_simp [hd1, hd2] at heq
      linear_combination heq
    rw [Pi.smul_apply, smul_eq_mul, hL_decomp s r₁ j, hL_decomp s r₂ j]
    field_simp [hd2]
    linear_combination L s.1 j * hcw
  let ts : TailIdx → Fin 4 → K := fun s r =>
    Classical.choose (IsAlgClosed.exists_pow_nat_eq (ws s r) (by norm_num : 0 < 2))
  have hts_sq : ∀ (s : TailIdx) (r : Fin 4), ts s r ^ 2 = ws s r := fun s r =>
    Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (ws s r) (by norm_num : 0 < 2))
  have hts_inj : ∀ s : TailIdx, Function.Injective (ts s) := by
    intro s r₁ r₂ heq
    apply hws_inj s
    rw [← hts_sq s r₁, ← hts_sq s r₂, heq]
  let lams : TailIdx → Fin 4 → K := fun s r =>
    (∏ j ∈ Finset.univ.erase r, (ts s r - ts s j))⁻¹
  let Ss : TailIdx → K := fun s => ∑ r : Fin 4, ts s r
  have hlams_ne : ∀ (s : TailIdx) (r : Fin 4), lams s r ≠ 0 :=
    fun s => (lagrange4_identities (hts_inj s)).1
  let αs : TailIdx → Fin 4 → K := fun s r =>
    Classical.choose (IsAlgClosed.exists_pow_nat_eq (lams s r / ds s r) (by norm_num : 0 < 2))
  have hαs_sq : ∀ (s : TailIdx) (r : Fin 4), αs s r ^ 2 = lams s r / ds s r := fun s r =>
    Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (lams s r / ds s r) (by norm_num : 0 < 2))
  have hαs_ne : ∀ (s : TailIdx) (r : Fin 4), αs s r ≠ 0 := by
    intro s r h0
    have hsq := hαs_sq s r
    rw [h0, zero_pow (by norm_num)] at hsq
    exact div_ne_zero (hlams_ne s r) (hds_ne s r) hsq.symm
  let p00 : TailIdx → K := fun s => (-Ss s + 1) / 2
  let p01 : TailIdx → K := fun s => i_im * (-Ss s - 1) / 2
  let a_coef : TailIdx → Fin 4 → K := fun s r => αs s r * (p00 s + ts s r)
  let b_coef : TailIdx → Fin 4 → K := fun s r => αs s r * (p01 s + i_im * ts s r)
  -- Verify the Lagrange rank-1 fold identity for every tail index s
  have hfold : ∀ s : TailIdx,
      ∑ r : Fin 4, linForm (k := k) (m := 2) (L (r4k r)) *
          (MvPolynomial.C (a_coef s r) * MvPolynomial.X (Sum.inr (s.1, 0)) +
           MvPolynomial.C (b_coef s r) * MvPolynomial.X (Sum.inr (s.1, 1))) ^ 2 =
        linForm (k := k) (m := 2) (L s.1) * quadBlock (k := k) (m := 2) s.1 := by
    intro s
    have ⟨_, hL0, hL1, hL2, hL3, hL4⟩ := lagrange4_identities (hts_inj s)
    have hda : ∀ r : Fin 4, ds s r * αs s r ^ 2 = lams s r := fun r => by
      rw [hαs_sq s r]; exact mul_div_cancel₀ _ (hds_ne s r)
    have hca : ∀ r : Fin 4, cs s r * αs s r ^ 2 = lams s r * ts s r ^ 2 := fun r => by
      have hcw : cs s r = ds s r * ts s r ^ 2 := by
        rw [hts_sq s r]; exact (mul_div_cancel₀ _ (hds_ne s r)).symm
      rw [hcw]; linear_combination ts s r ^ 2 * hda r
    have hM00 : ∑ r : Fin 4, ds s r * a_coef s r ^ 2 = 0 := by
      have hrew : ∀ r : Fin 4, ds s r * a_coef s r ^ 2 =
          p00 s ^ 2 * lams s r + 2 * p00 s * (lams s r * ts s r) + (lams s r * ts s r ^ 2) := by
        intro r; dsimp only [a_coef]
        linear_combination (p00 s + ts s r) ^ 2 * hda r
      simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hL0, hL1, hL2]; ring
    have hM01 : ∑ r : Fin 4, ds s r * (a_coef s r * b_coef s r) = 0 := by
      have hrew : ∀ r : Fin 4, ds s r * (a_coef s r * b_coef s r) =
          p00 s * p01 s * lams s r + (p00 s * i_im + p01 s) * (lams s r * ts s r) +
          i_im * (lams s r * ts s r ^ 2) := by
        intro r; dsimp only [a_coef, b_coef]
        linear_combination (p00 s + ts s r) * (p01 s + i_im * ts s r) * hda r
      simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hL0, hL1, hL2]; ring
    have hM11 : ∑ r : Fin 4, ds s r * b_coef s r ^ 2 = 0 := by
      have hrew : ∀ r : Fin 4, ds s r * b_coef s r ^ 2 =
          p01 s ^ 2 * lams s r + 2 * p01 s * i_im * (lams s r * ts s r) +
          i_im ^ 2 * (lams s r * ts s r ^ 2) := by
        intro r; dsimp only [b_coef]
        linear_combination (p01 s + i_im * ts s r) ^ 2 * hda r
      simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hL0, hL1, hL2]; ring
    have hL00 : ∑ r : Fin 4, cs s r * a_coef s r ^ 2 = 1 := by
      have hrew : ∀ r : Fin 4, cs s r * a_coef s r ^ 2 =
          p00 s ^ 2 * (lams s r * ts s r ^ 2) + 2 * p00 s * (lams s r * ts s r ^ 3) +
          (lams s r * ts s r ^ 4) := by
        intro r; dsimp only [a_coef]
        linear_combination (p00 s + ts s r) ^ 2 * hca r
      simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hL2, hL3, hL4]
      dsimp only [p00, Ss]
      have h2 : (2 : K) ≠ 0 := two_ne_zero
      field_simp [h2]; ring
    have hL01 : ∑ r : Fin 4, cs s r * (a_coef s r * b_coef s r) = 0 := by
      have hrew : ∀ r : Fin 4, cs s r * (a_coef s r * b_coef s r) =
          p00 s * p01 s * (lams s r * ts s r ^ 2) + (p00 s * i_im + p01 s) * (lams s r * ts s r ^ 3) +
          i_im * (lams s r * ts s r ^ 4) := by
        intro r; dsimp only [a_coef, b_coef]
        linear_combination (p00 s + ts s r) * (p01 s + i_im * ts s r) * hca r
      simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hL2, hL3, hL4]
      dsimp only [p00, p01, Ss]
      have h2 : (2 : K) ≠ 0 := two_ne_zero
      field_simp [h2]; ring
    have hL11 : ∑ r : Fin 4, cs s r * b_coef s r ^ 2 = 1 := by
      have hrew : ∀ r : Fin 4, cs s r * b_coef s r ^ 2 =
          p01 s ^ 2 * (lams s r * ts s r ^ 2) + 2 * p01 s * i_im * (lams s r * ts s r ^ 3) +
          i_im ^ 2 * (lams s r * ts s r ^ 4) := by
        intro r; dsimp only [b_coef]
        linear_combination (p01 s + i_im * ts s r) ^ 2 * hca r
      simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hL2, hL3, hL4]
      dsimp only [p01, Ss]
      have h2 : (2 : K) ≠ 0 := two_ne_zero
      have hrew2 : (i_im * (-∑ r : Fin 4, ts s r - 1) / 2) ^ 2 * 0 +
          2 * (i_im * (-∑ r : Fin 4, ts s r - 1) / 2) * i_im * 1 +
          i_im ^ 2 * ∑ r : Fin 4, ts s r = -i_im ^ 2 := by
        field_simp [h2]; ring
      rw [hrew2, hi_im]; ring
    set U0 : MvPolynomial (VarIdx k 2) K := MvPolynomial.X (Sum.inr (s.1, 0))
    set U1 : MvPolynomial (VarIdx k 2) K := MvPolynomial.X (Sum.inr (s.1, 1))
    set Ls : MvPolynomial (VarIdx k 2) K := linForm (k := k) (m := 2) (L s.1)
    set MsP : MvPolynomial (VarIdx k 2) K := linForm (k := k) (m := 2) (Ms s)
    have hexpand : ∀ r : Fin 4,
        linForm (k := k) (m := 2) (L (r4k r)) * (MvPolynomial.C (a_coef s r) * U0 + MvPolynomial.C (b_coef s r) * U1) ^ 2 =
          MvPolynomial.C (cs s r * a_coef s r ^ 2) * (Ls * U0 ^ 2) +
          MvPolynomial.C (cs s r * (a_coef s r * b_coef s r)) * (2 * Ls * U0 * U1) +
          MvPolynomial.C (cs s r * b_coef s r ^ 2) * (Ls * U1 ^ 2) +
          MvPolynomial.C (ds s r * a_coef s r ^ 2) * (MsP * U0 ^ 2) +
          MvPolynomial.C (ds s r * (a_coef s r * b_coef s r)) * (2 * MsP * U0 * U1) +
          MvPolynomial.C (ds s r * b_coef s r ^ 2) * (MsP * U1 ^ 2) := by
      intro r
      rw [hlin_decomp s r]
      simp only [map_mul, map_pow]
      ring
    simp_rw [hexpand, Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum]
    rw [hL00, hL01, hL11, hM00, hM01, hM11, map_one, map_zero]
    simp only [quadBlock, Fin.sum_univ_two, U0, U1, Ls]
    ring
  -- Step 4: Define the 4-point scheme I = ⨅ r : Fin 4, kerGradedEval K (fTilde r)
  let uTilde : Fin 4 → Fin k × Fin 2 → IdxM → K := fun r p =>
    if hp : p.1.val < 4 then
      if p.1.val = r.val then Pi.single (Sum.inl p.2) (1 : K) else 0
    else
      Pi.single (Sum.inr (⟨p.1, by omega⟩ : TailIdx)) (if p.2 = 0 then a_coef ⟨p.1, by omega⟩ r else b_coef ⟨p.1, by omega⟩ r)
  let fTilde : Fin 4 → VarIdx k 2 → GorAlg K IdxM := fun r v => match v with
    | Sum.inl j => ⟨L (r4k r) j, 0, 0⟩
    | Sum.inr p => ⟨0, uTilde r p, 0⟩
  let I : Ideal (MvPolynomial (VarIdx k 2) K) := ⨅ r : Fin 4, kerGradedEval K (fTilde r)
  have hIhom : IsHomogeneousIdeal I :=
    isHomogeneousIdeal_iInf _ fun r => isHomogeneousIdeal_kerGradedEval _
  have hIsat : IsSaturated I := by
    apply isSaturated_iInf; intro r
    obtain ⟨j₀, hj₀⟩ := pickNzCoord (hL.1 (r4k r))
    exact isSaturated_kerGradedEval (fTilde r) (a₀ := Sum.inl j₀) ((gorAlg_isUnit_iff _).mpr hj₀)
  -- Step 5: Apolarity of I to formF 3 L
  let Fr : Fin 4 → MvPolynomial (VarIdx k 2) K := fun r =>
    linForm (k := k) (m := 2) (L (r4k r)) *
      ∑ idx : IdxM, (∑ p : Fin k × Fin 2, MvPolynomial.C (uTilde r p idx) * MvPolynomial.X (Sum.inr p)) ^ 2
  have hFr_eq : ∀ r : Fin 4,
      Fr r = linForm (k := k) (m := 2) (L (r4k r)) *
        (quadBlock (k := k) (m := 2) (r4k r) +
          ∑ s : TailIdx,
            (MvPolynomial.C (a_coef s r) * MvPolynomial.X (Sum.inr (s.1, 0)) +
             MvPolynomial.C (b_coef s r) * MvPolynomial.X (Sum.inr (s.1, 1))) ^ 2) := by
    intro r
    dsimp only [Fr]
    congr 1
    rw [Fintype.sum_sum_type]
    congr 1
    · unfold quadBlock
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [Finset.sum_eq_single (r4k r, i)]
      · simp [uTilde, r4k]
      · intro p _ hne
        have h0 : uTilde r p (Sum.inl i) = 0 := by
          by_cases h1 : p.1.val < 4
          · by_cases h2 : p.1.val = r.val
            · have hp2 : p.2 ≠ i := fun hp2 => hne (Prod.ext (Fin.ext h2) hp2)
              simp only [uTilde, h1, ↓reduceDIte]
              simp only [h2, ↓reduceIte]
              rw [Pi.single_eq_of_ne (fun h => hp2 (Sum.inl.inj h).symm)]
            · simp [uTilde, h1, h2]
          · simp only [uTilde, h1, ↓reduceDIte]
            rw [Pi.single_eq_of_ne (by simp)]
        rw [h0, map_zero, zero_mul]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      have hpair : (∑ p : Fin k × Fin 2,
          MvPolynomial.C (uTilde r p (Sum.inr s)) * MvPolynomial.X (Sum.inr p : VarIdx k 2)) =
          ∑ i : Fin 2, MvPolynomial.C (uTilde r (s.1, i) (Sum.inr s)) *
            MvPolynomial.X (Sum.inr (s.1, i) : VarIdx k 2) := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single s.1]
        · intro q _ hqs
          apply Finset.sum_eq_zero; intro i _
          have h0 : uTilde r (q, i) (Sum.inr s) = 0 := by
            by_cases h1 : q.val < 4
            · by_cases h2 : q.val = r.val
              · simp only [uTilde, h1, ↓reduceDIte]
                simp only [h2, ↓reduceIte]
                rw [Pi.single_eq_of_ne (by simp)]
              · simp [uTilde, h1, h2]
            · simp only [uTilde, h1, ↓reduceDIte]
              rw [Pi.single_eq_of_ne (fun h => hqs (congrArg Subtype.val (Sum.inr.inj h)).symm)]
          rw [h0, map_zero, zero_mul]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      rw [hpair, Fin.sum_univ_two]
      have hs4 : ¬ s.1.val < 4 := by have := s.2; omega
      have hs_eta : (⟨s.1, by omega⟩ : TailIdx) = s := Subtype.eta s _
      simp [uTilde, hs4, hs_eta]
  have hF_sum : ∑ r : Fin 4, Fr r = formF (m := 2) 3 L := by
    simp_rw [hFr_eq, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [hfold]
    unfold formF
    simp only [Nat.reduceSub, pow_one]
    have hsplit : (∑ p : Fin k, linForm (k := k) (m := 2) (L p) * quadBlock (k := k) (m := 2) p) =
        (∑ p ∈ Finset.univ.filter (fun p : Fin k => p.val < 4), linForm (L p) * quadBlock p) +
        (∑ p ∈ Finset.univ.filter (fun p : Fin k => ¬ p.val < 4), linForm (L p) * quadBlock p) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin k => p.val < 4) _).symm
    rw [hsplit]
    congr 1
    · symm
      refine Finset.sum_nbij' (fun p => if hp : p.val < 4 then ⟨p.val, hp⟩ else 0) r4k ?_ ?_ ?_ ?_ ?_
      · intro p _; exact Finset.mem_univ _
      · intro r _; simp [r4k]
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp [hp, r4k]
      · intro r _
        simp [r4k]
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp [hp, r4k]
    · symm
      refine Finset.sum_nbij' (fun p => if hp : ¬ p.val < 4 then ⟨p, by omega⟩ else ⟨⟨4, by omega⟩, le_rfl⟩)
        Subtype.val ?_ ?_ ?_ ?_ ?_
      · intro p _; exact Finset.mem_univ _
      · intro s _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := s.2; omega
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp [hp]
      · intro s _
        have hs : ¬ s.1.val < 4 := by have := s.2; omega
        simp [hs]
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp [hp]
  have hIap : IsApolar I (formF (m := 2) 3 L) := by
    rw [← hF_sum]
    apply isApolar_iInf_sum
    intro r
    have hFr_hom : Fr r ∈ MvPolynomial.homogeneousSubmodule (VarIdx k 2) K 3 := by
      have h1 : (linForm (k := k) (m := 2) (L (r4k r))).IsHomogeneous 1 := by
        unfold linForm
        exact ((MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X K _)).add
          ((MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X K _))
      have h2 : (∑ idx : IdxM, (∑ p : Fin k × Fin 2,
          MvPolynomial.C (uTilde r p idx) * MvPolynomial.X (Sum.inr p : VarIdx k 2)) ^ 2).IsHomogeneous 2 := by
        apply MvPolynomial.IsHomogeneous.sum; intro idx _
        have hlin : (∑ p : Fin k × Fin 2,
            MvPolynomial.C (uTilde r p idx) * MvPolynomial.X (Sum.inr p : VarIdx k 2)).IsHomogeneous 1 := by
          apply MvPolynomial.IsHomogeneous.sum; intro p _
          simpa using (MvPolynomial.isHomogeneous_C (VarIdx k 2) (uTilde r p idx)).mul
            (MvPolynomial.isHomogeneous_X K (Sum.inr p : VarIdx k 2))
        simpa using hlin.pow 2
      simpa [Fr] using h1.mul h2
    apply isApolar_of_deg_d (isHomogeneousIdeal_kerGradedEval (fTilde r)) hFr_hom
    intro h hh hmem
    have hev0 : evalA K (fTilde r) h = 0 := by
      have h1 := (mem_kerGradedEval_iff (fTilde r) h).mp hmem 3
      rwa [MvPolynomial.homogeneousComponent_of_mem hh, ite_eq_left rfl] at h1
    rw [constantCoeff_apolarAct_gorAlg_deg3 (L (r4k r)) (uTilde r) h hh, hev0, GorAlg.zero_c2, mul_zero]
  -- Step 6: Surjectivity of evaluation at every j ≥ 3 -> hilbertFn I j = 4 * k
  have hHF : ∀ j : ℕ, 3 ≤ j → hilbertFn I j = 4 * k := by
    intro j hj
    rw [hilbertFn_iInf_kerGradedEval]
    set Ψ : MvPolynomial.homogeneousSubmodule (VarIdx k 2) K j →ₗ[K] (Fin 4 → GorAlg K IdxM) :=
      LinearMap.pi fun r : Fin 4 =>
        (evalA K (fTilde r)).toLinearMap.comp (MvPolynomial.homogeneousSubmodule (VarIdx k 2) K j).subtype
    have hdualNr_eval : ∀ r : Fin 4,
        evalA K (fTilde r) (dualNr (k := k) (m := 2) (hL.1 (r4k r))) = 1 := by
      intro r
      unfold dualNr
      simp only [evalA, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
      apply GorAlg.ext
      · rw [GorAlg.mul_c0, GorAlg.algMap_c0, GorAlg.one_c0]
        exact inv_mul_cancel₀ (pickNzCoord (hL.1 (r4k r))).2
      · funext idx; rw [GorAlg.mul_c1, GorAlg.algMap_c0, GorAlg.algMap_c1, GorAlg.one_c1]; simp [fTilde]
      · simp [GorAlg.mul_c2, GorAlg.algMap_c0, GorAlg.algMap_c1, GorAlg.algMap_c2, GorAlg.one_c2, fTilde]
    have hhit2 : ∀ u2 : Fin 4 → K,
        (fun r : Fin 4 => (⟨0, 0, u2 r⟩ : GorAlg K IdxM)) ∈ LinearMap.range Ψ := by
      intro u2
      let h : MvPolynomial (VarIdx k 2) K :=
        ∑ r : Fin 4, MvPolynomial.C (u2 r) *
          (dualNr (k := k) (m := 2) (hL.1 (r4k r)) ^ (j - 2) *
            MvPolynomial.X (Sum.inr (r4k r, 0)) ^ 2)
      have hh : h.IsHomogeneous j := by
        apply MvPolynomial.IsHomogeneous.sum; intro r _
        have h1 := (MvPolynomial.isHomogeneous_C (VarIdx k 2) (u2 r)).mul
          (((dualNr_isHomogeneous (k := k) (m := 2) (hL.1 (r4k r))).pow (j - 2)).mul
            ((MvPolynomial.isHomogeneous_X K (Sum.inr (r4k r, 0) : VarIdx k 2)).pow 2))
        have hdeg : 0 + (1 * (j - 2) + 1 * 2) = j := by omega
        rwa [hdeg] at h1
      refine ⟨⟨h, hh⟩, funext fun r => ?_⟩
      change evalA K (fTilde r) h = ⟨0, 0, u2 r⟩
      simp only [h, map_sum, map_mul, map_pow]
      rw [Finset.sum_eq_single r]
      · rw [hdualNr_eval r, one_pow, one_mul]
        have hX : evalA K (fTilde r) (MvPolynomial.X (Sum.inr (r4k r, 0))) =
            ⟨0, Pi.single (Sum.inl 0) 1, 0⟩ := by
          simp [evalA, fTilde, uTilde, r4k]
        rw [hX, pow_two]
        apply GorAlg.ext
        · simp [evalA, GorAlg.mul_c0, GorAlg.algMap_c0]
        · funext idx; simp [evalA, GorAlg.mul_c0, GorAlg.mul_c1, GorAlg.algMap_c0, GorAlg.algMap_c1]
        · simp only [evalA, MvPolynomial.aeval_C, GorAlg.mul_c2, GorAlg.mul_c0, GorAlg.mul_c1,
            GorAlg.algMap_c0, GorAlg.algMap_c1, GorAlg.algMap_c2, zero_mul, mul_zero, add_zero,
            zero_add, Finset.sum_const_zero]
          rw [sum_single_mul_single, ite_eq_left rfl, mul_one]
      · intro r' _ hne
        have hX0 : evalA K (fTilde r) (MvPolynomial.X (Sum.inr (r4k r', 0))) = 0 := by
          have hne' : r'.val ≠ r.val := fun hv => hne (Fin.ext hv)
          simp [evalA, fTilde, uTilde, r4k, hne']; rfl
        rw [hX0, zero_pow (by norm_num), mul_zero, mul_zero]
      · intro habs; exact absurd (Finset.mem_univ r) habs
    have hhit1_inl : ∀ u1 : Fin 4 → Fin 2 → K,
        (fun r : Fin 4 => (⟨0, Sum.elim (u1 r) (fun _ => 0), 0⟩ : GorAlg K IdxM)) ∈ LinearMap.range Ψ := by
      intro u1
      let h : MvPolynomial (VarIdx k 2) K :=
        ∑ r : Fin 4, ∑ i : Fin 2, MvPolynomial.C (u1 r i) *
          (dualNr (k := k) (m := 2) (hL.1 (r4k r)) ^ (j - 1) *
            MvPolynomial.X (Sum.inr (r4k r, i)))
      have hh : h.IsHomogeneous j := by
        apply MvPolynomial.IsHomogeneous.sum; intro r _
        apply MvPolynomial.IsHomogeneous.sum; intro i _
        have h1 := (MvPolynomial.isHomogeneous_C (VarIdx k 2) (u1 r i)).mul
          (((dualNr_isHomogeneous (k := k) (m := 2) (hL.1 (r4k r))).pow (j - 1)).mul
            (MvPolynomial.isHomogeneous_X K (Sum.inr (r4k r, i) : VarIdx k 2)))
        have hdeg : 0 + (1 * (j - 1) + 1) = j := by omega
        rwa [hdeg] at h1
      refine ⟨⟨h, hh⟩, funext fun r => ?_⟩
      change evalA K (fTilde r) h = ⟨0, Sum.elim (u1 r) (fun _ => 0), 0⟩
      simp only [h, map_sum, map_mul, map_pow]
      rw [Finset.sum_eq_single r]
      · apply GorAlg.ext
        · rw [GorAlg.sum_c0]
          apply Finset.sum_eq_zero; intro i _
          simp [evalA, fTilde, GorAlg.mul_c0, GorAlg.algMap_c0]
        · funext idx
          rw [GorAlg.sum_c1]
          cases idx with
          | inl i₀ =>
            rw [Finset.sum_eq_single i₀]
            · rw [hdualNr_eval r, one_pow, one_mul]
              simp [evalA, fTilde, uTilde, r4k, GorAlg.mul_c1, GorAlg.algMap_c0, GorAlg.algMap_c1]
            · intro i _ hne
              rw [hdualNr_eval r, one_pow, one_mul]
              simp [evalA, fTilde, uTilde, r4k, GorAlg.mul_c1, GorAlg.algMap_c0, GorAlg.algMap_c1,
                Pi.single_eq_of_ne (fun h => hne (Sum.inl.inj h).symm)]
            · intro habs; exact absurd (Finset.mem_univ _) habs
          | inr s =>
            apply Finset.sum_eq_zero; intro i _
            rw [hdualNr_eval r, one_pow, one_mul]
            simp [evalA, fTilde, uTilde, r4k, GorAlg.mul_c1, GorAlg.algMap_c0, GorAlg.algMap_c1]
        · rw [GorAlg.sum_c2]
          apply Finset.sum_eq_zero; intro i _
          rw [hdualNr_eval r, one_pow, one_mul]
          simp [evalA, fTilde, GorAlg.mul_c2, GorAlg.algMap_c0, GorAlg.algMap_c1, GorAlg.algMap_c2]
      · intro r' _ hne
        apply Finset.sum_eq_zero; intro i _
        have hne' : r'.val ≠ r.val := fun hv => hne (Fin.ext hv)
        have hX0 : evalA K (fTilde r) (MvPolynomial.X (Sum.inr (r4k r', i))) = 0 := by
          simp [evalA, fTilde, uTilde, r4k, hne']; rfl
        rw [hX0, mul_zero, mul_zero]
      · intro habs; exact absurd (Finset.mem_univ r) habs
    have hhit1_inr_single : ∀ (s : TailIdx) (y : Fin 4 → K),
        (fun r : Fin 4 => (⟨0, Pi.single (Sum.inr s) (y r), 0⟩ : GorAlg K IdxM)) ∈ LinearMap.range Ψ := by
      intro s y
      let ξs : MvPolynomial (VarIdx k 2) K :=
        MvPolynomial.C (Ms s 1 / dets s) * MvPolynomial.X (Sum.inl 0) -
        MvPolynomial.C (Ms s 0 / dets s) * MvPolynomial.X (Sum.inl 1)
      let ηs : MvPolynomial (VarIdx k 2) K :=
        MvPolynomial.C (-L s.1 1 / dets s) * MvPolynomial.X (Sum.inl 0) +
        MvPolynomial.C (L s.1 0 / dets s) * MvPolynomial.X (Sum.inl 1)
      have hξ_hom : ξs.IsHomogeneous 1 :=
        ((MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X K _)).sub
          ((MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X K _))
      have hη_hom : ηs.IsHomogeneous 1 :=
        ((MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X K _)).add
          ((MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X K _))
      have hξ_eval : ∀ r : Fin 4, evalA K (fTilde r) ξs = ⟨cs s r, 0, 0⟩ := by
        intro r
        apply GorAlg.ext
        · simp only [ξs, evalA, map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
            GorAlg.sub_c0, GorAlg.mul_c0, GorAlg.algMap_c0, fTilde, cs]
          ring
        · funext idx
          simp [ξs, evalA, fTilde, GorAlg.sub_c1, GorAlg.mul_c1, GorAlg.algMap_c0, GorAlg.algMap_c1]
        · simp [ξs, evalA, fTilde, GorAlg.sub_c2, GorAlg.mul_c2, GorAlg.algMap_c0, GorAlg.algMap_c1,
            GorAlg.algMap_c2]
      have hη_eval : ∀ r : Fin 4, evalA K (fTilde r) ηs = ⟨ds s r, 0, 0⟩ := by
        intro r
        apply GorAlg.ext
        · simp only [ηs, evalA, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
            GorAlg.add_c0, GorAlg.mul_c0, GorAlg.algMap_c0, fTilde, ds]
          ring
        · funext idx
          simp [ηs, evalA, fTilde, GorAlg.add_c1, GorAlg.mul_c1, GorAlg.algMap_c0, GorAlg.algMap_c1]
        · simp [ηs, evalA, fTilde, GorAlg.add_c2, GorAlg.mul_c2, GorAlg.algMap_c0, GorAlg.algMap_c1,
            GorAlg.algMap_c2]
      let U0s : MvPolynomial (VarIdx k 2) K :=
        MvPolynomial.C (1 : K) * MvPolynomial.X (Sum.inr (s.1, 0)) -
        MvPolynomial.C (i_im⁻¹) * MvPolynomial.X (Sum.inr (s.1, 1))
      -- Actually use exact inverse of P₀^T:
      -- a = α(p00 + t), b = α(p01 + i_im * t)
      -- i_im * a - b = α(i_im * p00 - p01) = α * i_im  =>  U0s = a - b/i_im gives α
      -- -p01 * a + p00 * b = α(p00 * i_im - p01) * t = α * i_im * t  =>  U1s = (-p01/i_im)a + (p00/i_im)b gives α * t
      let U1s : MvPolynomial (VarIdx k 2) K :=
        MvPolynomial.C (-p01 s / i_im) * MvPolynomial.X (Sum.inr (s.1, 0)) +
        MvPolynomial.C (p00 s / i_im) * MvPolynomial.X (Sum.inr (s.1, 1))
      have hU0_hom : U0s.IsHomogeneous 1 :=
        ((MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X K _)).sub
          ((MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X K _))
      have hU1_hom : U1s.IsHomogeneous 1 :=
        ((MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X K _)).add
          ((MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X K _))
      have hdetP : i_im * p00 s - p01 s = i_im := by
        dsimp only [p00, p01]
        have h2 : (2 : K) ≠ 0 := two_ne_zero
        field_simp [h2]; ring
      have hs4 : ¬ s.1.val < 4 := by have := s.2; omega
      have hs_eta : (⟨s.1, by omega⟩ : TailIdx) = s := Subtype.eta s _
      have hU0_eval : ∀ r : Fin 4, evalA K (fTilde r) U0s = ⟨0, Pi.single (Sum.inr s) (αs s r), 0⟩ := by
        intro r
        apply GorAlg.ext
        · simp [U0s, evalA, fTilde, GorAlg.sub_c0, GorAlg.mul_c0, GorAlg.algMap_c0]
        · funext idx
          simp only [U0s, evalA, map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
            GorAlg.sub_c1, GorAlg.mul_c1, GorAlg.algMap_c0, GorAlg.algMap_c1, fTilde, uTilde, hs4,
            ↓reduceDIte, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self, zero_mul, add_zero,
            hs_eta]
          by_cases hidx : idx = Sum.inr s
          · subst hidx
            simp only [Pi.single_eq_same, one_mul]
            dsimp only [a_coef, b_coef]
            field_simp [hi_im_ne]
            linear_combination αs s r * hdetP
          · simp [Pi.single_eq_of_ne hidx]
        · simp [U0s, evalA, fTilde, GorAlg.sub_c2, GorAlg.mul_c2, GorAlg.algMap_c0, GorAlg.algMap_c1,
            GorAlg.algMap_c2]
      have hU1_eval : ∀ r : Fin 4, evalA K (fTilde r) U1s = ⟨0, Pi.single (Sum.inr s) (αs s r * ts s r), 0⟩ := by
        intro r
        apply GorAlg.ext
        · simp [U1s, evalA, fTilde, GorAlg.add_c0, GorAlg.mul_c0, GorAlg.algMap_c0]
        · funext idx
          simp only [U1s, evalA, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
            GorAlg.add_c1, GorAlg.mul_c1, GorAlg.algMap_c0, GorAlg.algMap_c1, fTilde, uTilde, hs4,
            ↓reduceDIte, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self, zero_mul, add_zero,
            hs_eta]
          by_cases hidx : idx = Sum.inr s
          · subst hidx
            simp only [Pi.single_eq_same]
            dsimp only [a_coef, b_coef]
            field_simp [hi_im_ne]
            linear_combination αs s r * ts s r * hdetP
          · simp [Pi.single_eq_of_ne hidx]
        · simp [U1s, evalA, fTilde, GorAlg.add_c2, GorAlg.mul_c2, GorAlg.algMap_c0, GorAlg.algMap_c1,
            GorAlg.algMap_c2]
      -- Solve 4x4 Vandermonde system
      let V : Matrix (Fin 4) (Fin 4) K := Matrix.vandermonde (ts s)
      have hVunit : IsUnit V.det := isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr (hts_inj s))
      let y' : Fin 4 → K := fun r => y r / (ds s r ^ (j - 1) * αs s r)
      let coef : Fin 4 → K := V⁻¹.mulVec y'
      have hVsolve : ∀ r : Fin 4, ∑ p : Fin 4, coef p * ts s r ^ p.val = y' r := by
        intro r
        have hmul : V.mulVec coef = y' := by
          dsimp only [coef]
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv V hVunit, Matrix.one_mulVec]
        have hr := congrFun hmul r
        rw [Matrix.mulVec, dotProduct] at hr
        rw [← hr]
        refine Finset.sum_congr rfl fun p _ => ?_
        dsimp only [V]
        rw [Matrix.vandermonde_apply, mul_comm]
      let g : Fin 4 → MvPolynomial (VarIdx k 2) K := fun p => match p.val with
        | 0 => ηs ^ (j - 1) * U0s
        | 1 => ηs ^ (j - 1) * U1s
        | 2 => ηs ^ (j - 2) * ξs * U0s
        | _ => ηs ^ (j - 2) * ξs * U1s
      have hg_hom : ∀ p : Fin 4, (g p).IsHomogeneous j := by
        intro p
        fin_cases p
        · have h1 := (hη_hom.pow (j - 1)).mul hU0_hom
          have hdeg : 1 * (j - 1) + 1 = j := by omega
          rw [hdeg] at h1; exact h1
        · have h1 := (hη_hom.pow (j - 1)).mul hU1_hom
          have hdeg : 1 * (j - 1) + 1 = j := by omega
          rw [hdeg] at h1; exact h1
        · have h1 := ((hη_hom.pow (j - 2)).mul hξ_hom).mul hU0_hom
          have hdeg : 1 * (j - 2) + 1 + 1 = j := by omega
          rw [hdeg] at h1; exact h1
        · have h1 := ((hη_hom.pow (j - 2)).mul hξ_hom).mul hU1_hom
          have hdeg : 1 * (j - 2) + 1 + 1 = j := by omega
          rw [hdeg] at h1; exact h1
      have hpow_c0 : ∀ (a : K) (n : ℕ), (⟨a, 0, 0⟩ : GorAlg K IdxM) ^ n = ⟨a ^ n, 0, 0⟩ := by
        intro a n
        induction n with
        | zero => rw [pow_zero, pow_zero]; rfl
        | succ n ih =>
          rw [pow_succ, ih, pow_succ]
          apply GorAlg.ext
          · rfl
          · funext idx; simp [GorAlg.mul_c1]
          · simp [GorAlg.mul_c2]
      have hg_eval : ∀ (p : Fin 4) (r : Fin 4),
          evalA K (fTilde r) (g p) = ⟨0, Pi.single (Sum.inr s) (ds s r ^ (j - 1) * αs s r * ts s r ^ p.val), 0⟩ := by
        intro p r
        have hcw : cs s r = ds s r * ts s r ^ 2 := by
          rw [hts_sq s r]; exact (mul_div_cancel₀ _ (hds_ne s r)).symm
        have hdpow : ds s r ^ (j - 2) * ds s r = ds s r ^ (j - 1) := by
          rw [← pow_succ]; congr 1; omega
        fin_cases p
        · change evalA K (fTilde r) (ηs ^ (j - 1) * U0s) = _
          rw [map_mul, map_pow, hη_eval r, hU0_eval r, hpow_c0]
          apply GorAlg.ext
          · simp [GorAlg.mul_c0]
          · funext idx; simp [GorAlg.mul_c1, Pi.single_apply]
          · simp [GorAlg.mul_c2]
        · change evalA K (fTilde r) (ηs ^ (j - 1) * U1s) = _
          rw [map_mul, map_pow, hη_eval r, hU1_eval r, hpow_c0]
          apply GorAlg.ext
          · simp [GorAlg.mul_c0]
          · funext idx; simp [GorAlg.mul_c1, Pi.single_apply, mul_assoc]
          · simp [GorAlg.mul_c2]
        · change evalA K (fTilde r) (ηs ^ (j - 2) * ξs * U0s) = _
          rw [map_mul, map_mul, map_pow, hη_eval r, hξ_eval r, hU0_eval r, hpow_c0]
          apply GorAlg.ext
          · simp [GorAlg.mul_c0]
          · funext idx
            simp only [GorAlg.mul_c0, GorAlg.mul_c1, Pi.zero_apply, zero_mul, add_zero]
            by_cases hidx : idx = Sum.inr s
            · subst hidx; simp only [Pi.single_eq_same]; rw [hcw]; linear_combination αs s r * ts s r ^ 2 * hdpow
            · simp [Pi.single_eq_of_ne hidx]
          · simp [GorAlg.mul_c2, GorAlg.mul_c1, GorAlg.mul_c0]
        · change evalA K (fTilde r) (ηs ^ (j - 2) * ξs * U1s) = _
          rw [map_mul, map_mul, map_pow, hη_eval r, hξ_eval r, hU1_eval r, hpow_c0]
          apply GorAlg.ext
          · simp [GorAlg.mul_c0]
          · funext idx
            simp only [GorAlg.mul_c0, GorAlg.mul_c1, Pi.zero_apply, zero_mul, add_zero]
            by_cases hidx : idx = Sum.inr s
            · subst hidx; simp only [Pi.single_eq_same]; rw [hcw]; linear_combination αs s r * ts s r ^ 3 * hdpow
            · simp [Pi.single_eq_of_ne hidx]
          · simp [GorAlg.mul_c2, GorAlg.mul_c1, GorAlg.mul_c0]
      let h : MvPolynomial (VarIdx k 2) K := ∑ p : Fin 4, MvPolynomial.C (coef p) * g p
      have hh : h.IsHomogeneous j := by
        apply MvPolynomial.IsHomogeneous.sum; intro p _
        simpa using (MvPolynomial.isHomogeneous_C _ _).mul (hg_hom p)
      refine ⟨⟨h, hh⟩, funext fun r => ?_⟩
      change evalA K (fTilde r) h = ⟨0, Pi.single (Sum.inr s) (y r), 0⟩
      simp only [h, map_sum, map_mul, hg_eval]
      apply GorAlg.ext
      · rw [GorAlg.sum_c0]; apply Finset.sum_eq_zero; intro p _
        simp [evalA, GorAlg.mul_c0]
      · funext idx
        rw [GorAlg.sum_c1]
        by_cases hidx : idx = Sum.inr s
        · subst hidx
          simp only [evalA, MvPolynomial.aeval_C, GorAlg.mul_c1, GorAlg.algMap_c0, GorAlg.algMap_c1,
            Pi.single_eq_same, zero_mul, add_zero]
          have hfact : (∑ p : Fin 4, coef p * (ds s r ^ (j - 1) * αs s r * ts s r ^ p.val)) =
              (ds s r ^ (j - 1) * αs s r) * ∑ p : Fin 4, coef p * ts s r ^ p.val := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
          rw [hfact, hVsolve r]
          exact mul_div_cancel₀ (y r) (mul_ne_zero (pow_ne_zero _ (hds_ne s r)) (hαs_ne s r))
        · simp [evalA, GorAlg.mul_c1, GorAlg.algMap_c0, GorAlg.algMap_c1, Pi.single_eq_of_ne hidx]
      · rw [GorAlg.sum_c2]; apply Finset.sum_eq_zero; intro p _
        simp [evalA, GorAlg.mul_c2, GorAlg.algMap_c0, GorAlg.algMap_c1, GorAlg.algMap_c2]
    have hhit1 : ∀ u1 : Fin 4 → IdxM → K,
        (fun r : Fin 4 => (⟨0, u1 r, 0⟩ : GorAlg K IdxM)) ∈ LinearMap.range Ψ := by
      intro u1
      have hinl := hhit1_inl (fun r i => u1 r (Sum.inl i))
      have hinr : (fun r : Fin 4 => (⟨0, Sum.elim (fun _ => 0) (fun s => u1 r (Sum.inr s)), 0⟩ : GorAlg K IdxM)) ∈
          LinearMap.range Ψ := by
        have hsum := Submodule.sum_mem (LinearMap.range Ψ) (t := (Finset.univ : Finset TailIdx))
          (fun s _ => hhit1_inr_single s (fun r => u1 r (Sum.inr s)))
        convert hsum using 1
        funext r
        apply GorAlg.ext
        · rw [Finset.sum_apply, GorAlg.sum_c0]; simp
        · funext idx
          rw [Finset.sum_apply, GorAlg.sum_c1]
          cases idx with
          | inl i => simp
          | inr s =>
            rw [Finset.sum_eq_single s (fun s' _ hne => by simp [Pi.single_eq_of_ne (fun h => hne (Sum.inr.inj h).symm)])
              (fun habs => absurd (Finset.mem_univ _) habs)]
            simp
        · rw [Finset.sum_apply, GorAlg.sum_c2]; simp
      have htot := Submodule.add_mem (LinearMap.range Ψ) hinl hinr
      convert htot using 1
      funext r
      apply GorAlg.ext
      · simp [GorAlg.add_c0]
      · funext idx; cases idx <;> simp [GorAlg.add_c1]
      · simp [GorAlg.add_c2]
    have hhit0 : ∀ u0 : Fin 4 → K,
        (fun r : Fin 4 => (⟨u0 r, 0, 0⟩ : GorAlg K IdxM)) ∈ LinearMap.range Ψ := by
      intro u0
      let L4 : Fin 4 → Fin 2 → K := fun r => L (r4k r)
      have hL4 : PairwiseNonProp L4 :=
        ⟨fun r => hL.1 (r4k r), fun r₁ r₂ hne => hL.2 (r4k r₁) (r4k r₂) (hr4k_inj.ne hne)⟩
      let evP : MvPolynomial.homogeneousSubmodule (VarIdx 4 2) K j →ₗ[K] (Fin 4 → K) :=
        { toFun := fun h r => MvPolynomial.eval (pointVec (L4 r)) h.1
          map_add' := fun x y => funext fun r => map_add _ _ _
          map_smul' := fun c x => funext fun r => by simp }
      have hev_surj : Function.Surjective evP := by
        rw [← LinearMap.range_eq_top]
        apply Submodule.eq_top_of_finrank_eq
        rw [evalP_finrank_eq L4 hL4 j, Module.finrank_fin_fun, min_eq_left (by omega)]
      obtain ⟨⟨h0, hh0⟩, hu0⟩ := hev_surj u0
      let πP : MvPolynomial (VarIdx 4 2) K →ₐ[K] MvPolynomial (VarIdx k 2) K :=
        MvPolynomial.aeval fun v => match v with
          | Sum.inl i => MvPolynomial.X (Sum.inl i)
          | Sum.inr _ => 0
      have hπP_hom : (πP h0).IsHomogeneous j := by
        rw [h0.as_sum, map_sum]
        apply MvPolynomial.IsHomogeneous.sum; intro α hα
        have hdeg : Finsupp.weight (1 : VarIdx 4 2 → ℕ) α = j := hh0 (MvPolynomial.mem_support_iff.mp hα)
        simp only [πP, MvPolynomial.aeval_monomial]
        by_cases hU : ∃ p, α (Sum.inr p) ≠ 0
        · obtain ⟨p, hp⟩ := hU
          have h0' : Finsupp.prod α (fun v n => (match v with | Sum.inl i => MvPolynomial.X (Sum.inl i) | Sum.inr _ => (0 : MvPolynomial (VarIdx k 2) K)) ^ n) = 0 := by
            rw [Finsupp.prod]; apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hp); simp [zero_pow hp]
          rw [h0', mul_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
        · push Not at hU
          rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type, Fin.prod_univ_two]
          have h1 : ∏ p : Fin 4 × Fin 2, (0 : MvPolynomial (VarIdx k 2) K) ^ α (Sum.inr p) = 1 :=
            Finset.prod_eq_one fun p _ => by rw [hU p, pow_zero]
          rw [h1, mul_one]
          have hPdeg : α (Sum.inl 0) + α (Sum.inl 1) = j := by
            rw [weight1_eq_fintype_sum, Fintype.sum_sum_type, Fin.sum_univ_two] at hdeg
            have hz : ∑ p : Fin 4 × Fin 2, α (Sum.inr p) = 0 := Finset.sum_eq_zero fun p _ => hU p
            omega
          have hhom := (MvPolynomial.isHomogeneous_C (VarIdx k 2) (h0.coeff α)).mul
            (((MvPolynomial.isHomogeneous_X K (Sum.inl 0 : VarIdx k 2)).pow (α (Sum.inl 0))).mul
              ((MvPolynomial.isHomogeneous_X K (Sum.inl 1 : VarIdx k 2)).pow (α (Sum.inl 1))))
          have : 0 + (1 * α (Sum.inl 0) + 1 * α (Sum.inl 1)) = j := by omega
          rwa [this] at hhom
      refine ⟨⟨πP h0, hπP_hom⟩, funext fun r => ?_⟩
      change evalA K (fTilde r) (πP h0) = ⟨u0 r, 0, 0⟩
      rw [← congrFun hu0 r]
      let lift0 : K →ₐ[K] GorAlg K IdxM := Algebra.ofId K (GorAlg K IdxM)
      change ((evalA K (fTilde r)).comp πP) h0 = (lift0.comp (MvPolynomial.aeval (pointVec (L4 r)))) h0
      congr 1; ext v
      cases v with
      | inl i => simp [πP, evalA, lift0, pointVec, fTilde, L4]; rfl
      | inr p => simp [πP, evalA, lift0, pointVec]
    have hsurj : Function.Surjective Ψ := by
      rw [← LinearMap.range_eq_top, eq_top_iff]
      intro g _
      have hsum := Submodule.add_mem (LinearMap.range Ψ)
        (Submodule.add_mem (LinearMap.range Ψ) (hhit0 fun r => (g r).c0) (hhit1 fun r => (g r).c1))
        (hhit2 fun r => (g r).c2)
      convert hsum using 1
      funext r
      exact GorAlg.ext (by rw [Pi.add_apply, Pi.add_apply, GorAlg.add_c0, GorAlg.add_c0]; ring)
        (funext fun idx => by rw [Pi.add_apply, Pi.add_apply, GorAlg.add_c1, GorAlg.add_c1]; simp)
        (by rw [Pi.add_apply, Pi.add_apply, GorAlg.add_c2, GorAlg.add_c2]; ring)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi_fintype]
    simp [gorAlg_finrank, hcard_IdxM]
    omega
  have ⟨hIzd, hIlen⟩ := isZeroDimScheme_and_len hIhom hIsat (L := 4 * k) (N := 3) (by omega) hHF
  have hIreg : schemeReg I ≤ 3 := schemeReg_le_of (by rw [hIlen]; exact hHF 3 le_rfl)
  -- Step 7: Exact 4-point support
  have hsupp : ∀ v, InSupport I v ↔
      ∃ r : Fin k, r.val < 4 ∧ ∃ c : K, c ≠ 0 ∧ v = c • pointVec (L r) := by
    intro v
    constructor
    · rintro ⟨hvne, hvI⟩
      have hvU : ∀ p : Fin k × Fin 2, v (Sum.inr p) = 0 := by
        intro p
        have hX3_mem : (MvPolynomial.X (Sum.inr p) : MvPolynomial (VarIdx k 2) K) ^ 3 ∈ I := by
          rw [Ideal.mem_iInf]; intro r
          rw [mem_kerGradedEval_iff]; intro d
          by_cases hd3 : d = 3
          · subst hd3
            have hhom3 : ((MvPolynomial.X (Sum.inr p) : MvPolynomial (VarIdx k 2) K) ^ 3).IsHomogeneous 3 := by
              simpa using (MvPolynomial.isHomogeneous_X K (Sum.inr p : VarIdx k 2)).pow 3
            rw [MvPolynomial.homogeneousComponent_of_mem hhom3, ite_eq_left rfl]
            simp only [evalA, map_pow, MvPolynomial.aeval_X, fTilde]
            rw [pow_succ, pow_two]
            apply GorAlg.ext
            · simp [GorAlg.mul_c0, GorAlg.zero_c0]
            · funext idx; simp [GorAlg.mul_c1, GorAlg.mul_c0, GorAlg.zero_c1]
            · simp [GorAlg.mul_c2, GorAlg.mul_c1, GorAlg.mul_c0, GorAlg.zero_c2]
          · rw [MvPolynomial.homogeneousComponent_eq_zero' d _ (fun α hα => by
              have hhom3 : ((MvPolynomial.X (Sum.inr p) : MvPolynomial (VarIdx k 2) K) ^ 3).IsHomogeneous 3 := by
                simpa using (MvPolynomial.isHomogeneous_X K (Sum.inr p : VarIdx k 2)).pow 3
              have hw := hhom3 (MvPolynomial.mem_support_iff.mp hα)
              rw [weight1_eq_sum] at hw
              intro heq; exact hd3 (heq.symm.trans hw)), map_zero]
        have hev0 := hvI _ hX3_mem
        rw [map_pow, MvPolynomial.eval_X] at hev0
        exact pow_eq_zero_iff (by norm_num) |>.mp hev0
      let prodMu : MvPolynomial (VarIdx k 2) K := ∏ r4 : Fin 4, dualMu (k := k) (m := 2) (L (r4k r4))
      have hprod_hom : prodMu.IsHomogeneous 4 := by
        have h4 : (4 : ℕ) = ∑ _r4 : Fin 4, 1 := by simp
        rw [h4]
        apply MvPolynomial.IsHomogeneous.prod
        intro r4 _
        unfold dualMu
        exact ((MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X K _)).sub
          ((MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X K _))
      have hprod_mem : prodMu ∈ I := by
        rw [Ideal.mem_iInf]; intro r
        rw [mem_kerGradedEval_iff]; intro d
        by_cases hd4 : d = 4
        · subst hd4
          rw [MvPolynomial.homogeneousComponent_of_mem hprod_hom, ite_eq_left rfl]
          dsimp only [prodMu]
          rw [map_prod]
          apply Finset.prod_eq_zero (Finset.mem_univ r)
          apply GorAlg.ext
          · simp only [dualMu, evalA, map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
              GorAlg.sub_c0, GorAlg.mul_c0, GorAlg.algMap_c0, GorAlg.zero_c0, fTilde]
            ring
          · funext idx
            simp [dualMu, evalA, fTilde, GorAlg.sub_c1, GorAlg.mul_c1, GorAlg.algMap_c0,
              GorAlg.algMap_c1, GorAlg.zero_c1]
          · simp [dualMu, evalA, fTilde, GorAlg.sub_c2, GorAlg.mul_c2, GorAlg.algMap_c0,
              GorAlg.algMap_c1, GorAlg.algMap_c2, GorAlg.zero_c2]
        · rw [MvPolynomial.homogeneousComponent_eq_zero' d _ (fun α hα => by
            have hw := hprod_hom (MvPolynomial.mem_support_iff.mp hα)
            rw [weight1_eq_sum] at hw
            intro heq; exact hd4 (heq.symm.trans hw)), map_zero]
      have hev_prod := hvI prodMu hprod_mem
      rw [map_prod, Finset.prod_eq_zero_iff] at hev_prod
      obtain ⟨r4, _, hr4⟩ := hev_prod
      simp only [dualMu, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at hr4
      obtain ⟨j₀, hj₀⟩ := pickNzCoord (hL.1 (r4k r4))
      let c : K := v (Sum.inl j₀) / L (r4k r4) j₀
      have hv_eq : v = c • pointVec (L (r4k r4)) := by
        funext x
        cases x with
        | inl j =>
          simp only [Pi.smul_apply, smul_eq_mul, pointVec, Sum.elim_inl, c]
          fin_cases j₀ <;> fin_cases j
          · exact (div_mul_cancel₀ _ hj₀).symm
          · change v (Sum.inl 1) = v (Sum.inl 0) / L (r4k r4) 0 * L (r4k r4) 1
            have hj₀' : L (r4k r4) 0 ≠ 0 := hj₀
            field_simp [hj₀']; linear_combination -hr4
          · change v (Sum.inl 0) = v (Sum.inl 1) / L (r4k r4) 1 * L (r4k r4) 0
            have hj₀' : L (r4k r4) 1 ≠ 0 := hj₀
            field_simp [hj₀']; linear_combination hr4
          · exact (div_mul_cancel₀ _ hj₀).symm
        | inr p =>
          simp [pointVec, hvU p]
      have hcne : c ≠ 0 := by
        intro hc0; rw [hc0, zero_smul] at hv_eq; exact hvne hv_eq
      exact ⟨r4k r4, r4.isLt, c, hcne, hv_eq⟩
    · rintro ⟨r, hr, c, hcne, rfl⟩
      let r4 : Fin 4 := ⟨r.val, hr⟩
      have hr4_eq : r4k r4 = r := Fin.ext rfl
      refine ⟨?_, ?_⟩
      · intro h0
        apply hL.1 r
        funext j
        have hj := congrFun h0 (Sum.inl j)
        simp only [Pi.smul_apply, smul_eq_mul, pointVec, Sum.elim_inl, Pi.zero_apply] at hj
        exact (mul_eq_zero.mp hj).resolve_left hcne
      · intro h hh
        have hh_r4 : h ∈ kerGradedEval K (fTilde r4) := Ideal.mem_iInf.mp hh r4
        let evC0 : GorAlg K IdxM →ₐ[K] K :=
          { toFun := GorAlg.c0
            map_one' := rfl
            map_mul' := fun _ _ => rfl
            map_zero' := rfl
            map_add' := fun _ _ => rfl
            commutes' := fun _ => rfl }
        have hcomp : evC0.comp (evalA K (fTilde r4)) = MvPolynomial.aeval (pointVec (L r)) := by
          ext v
          cases v with
          | inl j => simp [evC0, evalA, fTilde, pointVec, hr4_eq]
          | inr p => simp [evC0, evalA, fTilde, pointVec]
        rw [← MvPolynomial.sum_homogeneousComponent h, map_sum]
        apply Finset.sum_eq_zero; intro j _
        rw [eval_smul_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous j h)]
        have hev0 : MvPolynomial.eval (pointVec (L r)) (MvPolynomial.homogeneousComponent j h) = 0 := by
          have h1 := (mem_kerGradedEval_iff (fTilde r4) h).mp hh_r4 j
          have h2 := congrArg evC0 h1
          rw [map_zero] at h2
          have h3 : (evC0.comp (evalA K (fTilde r4))) (MvPolynomial.homogeneousComponent j h) = 0 := h2
          rw [hcomp] at h3
          simpa [MvPolynomial.aeval_def] using h3
        rw [hev0, mul_zero]
  exact ⟨I, hIzd, hIap, hIlen, hIreg, hsupp⟩

end Apolar071

end
