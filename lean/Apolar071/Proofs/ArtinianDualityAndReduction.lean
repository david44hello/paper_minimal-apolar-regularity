/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Apolar071.Defs.Counterexample
public import Apolar071.Proofs.NaturalSchemeAndSharpness
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Artinian Duality, Subscheme Regularity Obstruction, and Colon-Ideal Reduction (Lane A1)

Foundational apolarity calculus, linear non-zerodivisor existence via associated primes,
Artinian primary decomposition for `0`-dimensional schemes, exact degree-`≤ 3` Artinian
duality, Lemma 2.2 (subscheme regularity obstruction), and Proposition 2.3 (colon-ideal
reduction from all degrees `d ≥ 4` to `d = 3`).
-/

public section

namespace Apolar071

universe u v

/-! ### Part 1: Exact `apolarAct` Calculus -/

section ApolarCalculus

variable {K : Type u} [Field K] {ι : Type v}

lemma finsupp_weight_one_eq_sum [Fintype ι] (α : ι →₀ ℕ) :
    Finsupp.weight (R := ℕ) (1 : ι → ℕ) α = ∑ a : ι, α a := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype]

lemma descFactorial_add_mul (n a b : ℕ) :
    n.descFactorial (a + b) = n.descFactorial a * (n - a).descFactorial b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, Nat.descFactorial_succ, Nat.descFactorial_succ, ih, Nat.sub_sub]
    ring

lemma isHomogeneous_monomial_of_weight {d : ℕ} (α : ι →₀ ℕ) (c : K)
    (h : Finsupp.weight (R := ℕ) (1 : ι → ℕ) α = d) :
    (MvPolynomial.monomial α c).IsHomogeneous d := by
  classical
  intro β hβ
  rw [MvPolynomial.coeff_monomial] at hβ
  split_ifs at hβ with hαβ
  · subst hαβ; exact h
  · exact absurd rfl hβ

lemma apolarMonomial_eq_sum_univ [Fintype ι] [DecidableEq ι]
    (α : ι →₀ ℕ) (F : MvPolynomial ι K) :
    apolarMonomial α F =
      ∑ β ∈ F.support,
        if α ≤ β then
          MvPolynomial.monomial (β - α)
            (F.coeff β * ∏ a : ι, ((β a).descFactorial (α a) : K))
        else 0 := by
  unfold apolarMonomial
  refine Finset.sum_congr rfl fun β _ => ?_
  split_ifs with h
  · congr 2
    refine Finset.prod_subset (Finset.subset_univ _) fun a _ ha => ?_
    rw [Finsupp.notMem_support_iff.mp ha, Nat.descFactorial_zero, Nat.cast_one]
  · rfl

lemma apolarMonomial_eq_sum_of_subset [Fintype ι] [DecidableEq ι]
    (α : ι →₀ ℕ) (F : MvPolynomial ι K) {s : Finset (ι →₀ ℕ)} (hs : F.support ⊆ s) :
    apolarMonomial α F =
      ∑ β ∈ s,
        if α ≤ β then
          MvPolynomial.monomial (β - α)
            (F.coeff β * ∏ a : ι, ((β a).descFactorial (α a) : K))
        else 0 := by
  rw [apolarMonomial_eq_sum_univ]
  refine Finset.sum_subset hs fun β _ hβ => ?_
  have hc : F.coeff β = 0 := MvPolynomial.notMem_support_iff.mp hβ
  simp [hc]

lemma apolarMonomial_zero_right (α : ι →₀ ℕ) :
    apolarMonomial (K := K) α 0 = 0 := by
  simp [apolarMonomial]

lemma apolarMonomial_add_right [Fintype ι] [DecidableEq ι]
    (α : ι →₀ ℕ) (F G : MvPolynomial ι K) :
    apolarMonomial α (F + G) = apolarMonomial α F + apolarMonomial α G := by
  rw [apolarMonomial_eq_sum_of_subset α (F + G) MvPolynomial.support_add,
      apolarMonomial_eq_sum_of_subset α F Finset.subset_union_left,
      apolarMonomial_eq_sum_of_subset α G Finset.subset_union_right,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  split_ifs
  · have hadd : (F + G).coeff β = F.coeff β + G.coeff β := by simp
    rw [hadd, add_mul, map_add]
  · simp

lemma apolarMonomial_smul_right [Fintype ι] [DecidableEq ι]
    (α : ι →₀ ℕ) (c : K) (F : MvPolynomial ι K) :
    apolarMonomial α (c • F) = c • apolarMonomial α F := by
  rw [apolarMonomial_eq_sum_of_subset α (c • F) MvPolynomial.support_smul,
      apolarMonomial_eq_sum_univ, Finset.smul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  split_ifs
  · rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc, MvPolynomial.smul_monomial, smul_eq_mul]
  · simp

lemma apolarMonomial_monomial [Fintype ι] [DecidableEq ι]
    (α β : ι →₀ ℕ) (c : K) :
    apolarMonomial α (MvPolynomial.monomial β c) =
      if α ≤ β then
        MvPolynomial.monomial (β - α)
          (c * ∏ a : ι, ((β a).descFactorial (α a) : K))
      else 0 := by
  rw [apolarMonomial_eq_sum_of_subset α _ MvPolynomial.support_monomial_subset,
      Finset.sum_singleton, MvPolynomial.coeff_monomial]
  simp

lemma apolarAct_eq_sum_of_subset (h F : MvPolynomial ι K)
    {s : Finset (ι →₀ ℕ)} (hs : h.support ⊆ s) :
    apolarAct h F = ∑ α ∈ s, h.coeff α • apolarMonomial α F := by
  unfold apolarAct
  refine Finset.sum_subset hs fun α _ hα => ?_
  have hc : h.coeff α = 0 := MvPolynomial.notMem_support_iff.mp hα
  simp [hc]

lemma apolarAct_zero_left (F : MvPolynomial ι K) : apolarAct (0 : MvPolynomial ι K) F = 0 := by
  simp [apolarAct]

lemma apolarAct_zero_right (h : MvPolynomial ι K) : apolarAct h (0 : MvPolynomial ι K) = 0 := by
  simp [apolarAct, apolarMonomial_zero_right]

lemma apolarAct_add_left [DecidableEq ι] (h₁ h₂ F : MvPolynomial ι K) :
    apolarAct (h₁ + h₂) F = apolarAct h₁ F + apolarAct h₂ F := by
  rw [apolarAct_eq_sum_of_subset (h₁ + h₂) F MvPolynomial.support_add,
      apolarAct_eq_sum_of_subset h₁ F Finset.subset_union_left,
      apolarAct_eq_sum_of_subset h₂ F Finset.subset_union_right,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hadd : (h₁ + h₂).coeff α = h₁.coeff α + h₂.coeff α := by simp
  rw [hadd, add_smul]

lemma apolarAct_add_right [Fintype ι] [DecidableEq ι] (h F G : MvPolynomial ι K) :
    apolarAct h (F + G) = apolarAct h F + apolarAct h G := by
  simp only [apolarAct, apolarMonomial_add_right, smul_add, Finset.sum_add_distrib]

lemma apolarAct_smul_left (c : K) (h F : MvPolynomial ι K) :
    apolarAct (c • h) F = c • apolarAct h F := by
  rw [apolarAct_eq_sum_of_subset (c • h) F MvPolynomial.support_smul, apolarAct, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [MvPolynomial.coeff_smul, smul_assoc]

lemma apolarAct_smul_right [Fintype ι] [DecidableEq ι]
    (h : MvPolynomial ι K) (c : K) (F : MvPolynomial ι K) :
    apolarAct h (c • F) = c • apolarAct h F := by
  unfold apolarAct
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [apolarMonomial_smul_right, smul_comm]

lemma apolarAct_sub_left [DecidableEq ι] (h₁ h₂ F : MvPolynomial ι K) :
    apolarAct (h₁ - h₂) F = apolarAct h₁ F - apolarAct h₂ F := by
  rw [sub_eq_add_neg, apolarAct_add_left, ← neg_one_smul K h₂, apolarAct_smul_left,
      neg_one_smul, ← sub_eq_add_neg]

lemma apolarAct_sub_right [Fintype ι] [DecidableEq ι] (h F G : MvPolynomial ι K) :
    apolarAct h (F - G) = apolarAct h F - apolarAct h G := by
  rw [sub_eq_add_neg, apolarAct_add_right, ← neg_one_smul K G, apolarAct_smul_right,
      neg_one_smul, ← sub_eq_add_neg]

lemma apolarAct_sum_left [DecidableEq ι] {α : Type*} (s : Finset α) (f : α → MvPolynomial ι K)
    (F : MvPolynomial ι K) :
    apolarAct (∑ i ∈ s, f i) F = ∑ i ∈ s, apolarAct (f i) F := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [apolarAct_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, apolarAct_add_left, ih, Finset.sum_insert ha]

lemma apolarAct_sum_right [Fintype ι] [DecidableEq ι] {α : Type*} (s : Finset α)
    (h : MvPolynomial ι K) (f : α → MvPolynomial ι K) :
    apolarAct h (∑ i ∈ s, f i) = ∑ i ∈ s, apolarAct h (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [apolarAct_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, apolarAct_add_right, ih, Finset.sum_insert ha]

lemma apolarAct_monomial_left [DecidableEq ι] (α : ι →₀ ℕ) (c : K) (F : MvPolynomial ι K) :
    apolarAct (MvPolynomial.monomial α c) F = c • apolarMonomial α F := by
  rw [apolarAct_eq_sum_of_subset _ F MvPolynomial.support_monomial_subset,
      Finset.sum_singleton, MvPolynomial.coeff_monomial]
  simp

lemma apolarAct_C_left [Fintype ι] [DecidableEq ι] (c : K) (F : MvPolynomial ι K) :
    apolarAct (MvPolynomial.C c) F = c • F := by
  rw [← MvPolynomial.monomial_zero', apolarAct_monomial_left]
  congr 1
  rw [apolarMonomial_eq_sum_univ]
  conv_rhs => rw [F.as_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp [Nat.descFactorial_zero]

lemma apolarAct_one_left [Fintype ι] [DecidableEq ι] (F : MvPolynomial ι K) :
    apolarAct (1 : MvPolynomial ι K) F = F := by
  rw [← map_one MvPolynomial.C, apolarAct_C_left, one_smul]

/-- Key associativity law of partial differentiation: `(h₁ * h₂) ∘ F = h₁ ∘ (h₂ ∘ F)`. -/
theorem apolarAct_mul [Fintype ι] [DecidableEq ι] (h₁ h₂ F : MvPolynomial ι K) :
    apolarAct (h₁ * h₂) F = apolarAct h₁ (apolarAct h₂ F) := by
  conv_lhs => rw [h₁.as_sum, h₂.as_sum, F.as_sum]
  conv_rhs => rw [h₁.as_sum, h₂.as_sum, F.as_sum]
  simp only [Finset.sum_mul, Finset.mul_sum, apolarAct_sum_left, apolarAct_sum_right]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α₂ _ =>
    Finset.sum_congr rfl fun α₁ _ => ?_
  rw [MvPolynomial.monomial_mul_monomial, apolarAct_monomial_left, apolarAct_monomial_left,
      apolarAct_monomial_left, apolarMonomial_smul_right, apolarMonomial_monomial,
      apolarMonomial_monomial]
  have hle : (α₁ + α₂ ≤ β) ↔ (α₂ ≤ β ∧ α₁ ≤ β - α₂) := by
    constructor
    · intro h
      refine ⟨le_trans le_add_self h, ?_⟩
      intro a
      simp only [Finsupp.coe_tsub, Pi.sub_apply]
      have ha := h a
      simp only [Finsupp.coe_add, Pi.add_apply] at ha
      omega
    · rintro ⟨h2, h1⟩ a
      have ha2 := h2 a
      have ha1 := h1 a
      simp only [Finsupp.coe_tsub, Pi.sub_apply] at ha1
      simp only [Finsupp.coe_add, Pi.add_apply]
      omega
  by_cases h2 : α₂ ≤ β
  · simp only [h2, ↓reduceIte, apolarMonomial_monomial]
    by_cases h1 : α₁ ≤ β - α₂
    · have h12 : α₁ + α₂ ≤ β := hle.mpr ⟨h2, h1⟩
      simp only [h1, h12, ↓reduceIte, MvPolynomial.smul_monomial, smul_eq_mul]
      have hsub : β - (α₁ + α₂) = β - α₂ - α₁ := by
        ext a
        simp only [Finsupp.coe_tsub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply]
        omega
      rw [hsub]
      congr 1
      have hprod :
          (∏ a : ι, ((β a).descFactorial ((α₁ + α₂) a) : K)) =
            (∏ a : ι, ((β a).descFactorial (α₂ a) : K)) *
              (∏ a : ι, (((β - α₂) a).descFactorial (α₁ a) : K)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun a _ => ?_
        simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
        rw [add_comm, descFactorial_add_mul, Nat.cast_mul]
      rw [hprod]
      ring
    · have h12 : ¬ (α₁ + α₂ ≤ β) := fun h => h1 (hle.mp h).2
      simp [h1, h12]
  · have h12 : ¬ (α₁ + α₂ ≤ β) := fun h => h2 (hle.mp h).1
    simp [h2, h12, apolarMonomial_zero_right]

lemma apolarAct_pow_succ [Fintype ι] [DecidableEq ι] (h F : MvPolynomial ι K) (n : ℕ) :
    apolarAct (h ^ (n + 1)) F = apolarAct h (apolarAct (h ^ n) F) := by
  rw [pow_succ', apolarAct_mul]

/-- Bilinear `K`-linear map form of `apolarAct`. -/
noncomputable def apolarActBilin [Fintype ι] [DecidableEq ι] :
    MvPolynomial ι K →ₗ[K] MvPolynomial ι K →ₗ[K] MvPolynomial ι K :=
  LinearMap.mk₂ K apolarAct apolarAct_add_left apolarAct_smul_left
    apolarAct_add_right (fun c h F => apolarAct_smul_right h c F)

lemma apolarMonomial_isHomogeneous [Fintype ι] [DecidableEq ι]
    {a d : ℕ} {α : ι →₀ ℕ} {F : MvPolynomial ι K}
    (hα : Finsupp.weight (R := ℕ) (1 : ι → ℕ) α = a) (hF : F.IsHomogeneous d) :
    (apolarMonomial α F).IsHomogeneous (d - a) := by
  rw [apolarMonomial_eq_sum_univ]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun β hβ => ?_
  split_ifs with hle
  · refine isHomogeneous_monomial_of_weight (β - α) _ ?_
    have hβd := hF (MvPolynomial.mem_support_iff.mp hβ)
    rw [finsupp_weight_one_eq_sum] at hα hβd ⊢
    have hsum : (∑ x : ι, (β - α) x) + (∑ x : ι, α x) = ∑ x : ι, β x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Finsupp.coe_tsub, Pi.sub_apply]
      exact Nat.sub_add_cancel (hle x)
    omega
  · exact MvPolynomial.isHomogeneous_zero _ _ _

lemma apolarAct_isHomogeneous [Fintype ι] [DecidableEq ι]
    {a d : ℕ} {h F : MvPolynomial ι K}
    (hh : h.IsHomogeneous a) (hF : F.IsHomogeneous d) :
    (apolarAct h F).IsHomogeneous (d - a) := by
  unfold apolarAct
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun α hα => ?_
  exact (MvPolynomial.mem_homogeneousSubmodule (d - a) _).mp
    (Submodule.smul_mem _ (h.coeff α)
      ((MvPolynomial.mem_homogeneousSubmodule (d - a) _).mpr
        (apolarMonomial_isHomogeneous (hh (MvPolynomial.mem_support_iff.mp hα)) hF)))

lemma apolarAct_eq_zero_of_lt [Fintype ι] [DecidableEq ι]
    {a d : ℕ} {h F : MvPolynomial ι K}
    (hh : h.IsHomogeneous a) (hF : F.IsHomogeneous d) (hlt : d < a) :
    apolarAct h F = 0 := by
  unfold apolarAct
  refine Finset.sum_eq_zero fun α hα => ?_
  have hαa := hh (MvPolynomial.mem_support_iff.mp hα)
  rw [finsupp_weight_one_eq_sum] at hαa
  have hzero : apolarMonomial α F = 0 := by
    rw [apolarMonomial_eq_sum_univ]
    refine Finset.sum_eq_zero fun β hβ => ?_
    have hβd := hF (MvPolynomial.mem_support_iff.mp hβ)
    rw [finsupp_weight_one_eq_sum] at hβd
    have hnotle : ¬ (α ≤ β) := fun hle => by
      have hle_sum : ∑ x : ι, α x ≤ ∑ x : ι, β x := Finset.sum_le_sum fun x _ => hle x
      omega
    simp [hnotle]
  simp [hzero]

lemma isHomogeneous_zero_eq_C [Fintype ι] [DecidableEq ι] {p : MvPolynomial ι K}
    (hp : p.IsHomogeneous 0) :
    p = MvPolynomial.C (MvPolynomial.constantCoeff p) := by
  ext β
  rw [MvPolynomial.coeff_C]
  split_ifs with h0
  · subst h0; rw [MvPolynomial.constantCoeff_eq]
  · by_contra hne
    have hβ0 := hp hne
    rw [finsupp_weight_one_eq_sum] at hβ0
    apply h0
    ext a
    have ha : β a ≤ ∑ x : ι, β x :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    omega

lemma apolarAct_eq_C_constantCoeff [Fintype ι] [DecidableEq ι]
    {d : ℕ} {h F : MvPolynomial ι K}
    (hh : h.IsHomogeneous d) (hF : F.IsHomogeneous d) :
    apolarAct h F = MvPolynomial.C (MvPolynomial.constantCoeff (apolarAct h F)) := by
  have h0 : (apolarAct h F).IsHomogeneous 0 := by
    simpa using apolarAct_isHomogeneous hh hF
  exact isHomogeneous_zero_eq_C h0

lemma constantCoeff_apolarAct_monomial_same_deg [Fintype ι] [DecidableEq ι]
    {d : ℕ} {α β : ι →₀ ℕ}
    (hα : Finsupp.weight (R := ℕ) (1 : ι → ℕ) α = d)
    (hβ : Finsupp.weight (R := ℕ) (1 : ι → ℕ) β = d) :
    MvPolynomial.constantCoeff (apolarAct (MvPolynomial.monomial α (1 : K))
      (MvPolynomial.monomial β (1 : K))) =
      if α = β then ∏ a : ι, ((α a).factorial : K) else 0 := by
  rw [apolarAct_monomial_left, one_smul, apolarMonomial_monomial, one_mul]
  by_cases heq : α = β
  · subst heq
    simp only [le_rfl, ↓reduceIte, tsub_self, MvPolynomial.constantCoeff_monomial]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [Nat.descFactorial_self]
  · simp only [heq, ↓reduceIte]
    split_ifs with hle
    · exfalso
      apply heq
      ext a
      by_contra hne
      have hlt : α a < β a := lt_of_le_of_ne (hle a) hne
      rw [finsupp_weight_one_eq_sum] at hα hβ
      have hsum : ∑ x : ι, α x < ∑ x : ι, β x :=
        Finset.sum_lt_sum (fun x _ => hle x) ⟨a, Finset.mem_univ a, hlt⟩
      omega
    · simp

/-- Nondegenerate symmetric pairing on degree-`d` homogeneous forms. -/
noncomputable def apolarPairing (K : Type u) [Field K] (ι : Type v) [Fintype ι] [DecidableEq ι]
    (d : ℕ) :
    MvPolynomial.homogeneousSubmodule ι K d →ₗ[K]
      MvPolynomial.homogeneousSubmodule ι K d →ₗ[K] K where
  toFun h :=
    { toFun := fun F => MvPolynomial.constantCoeff (apolarAct h.1 F.1)
      map_add' := fun F G => by simp [apolarAct_add_right]
      map_smul' := fun c F => by
        simp [apolarAct_smul_right, MvPolynomial.constantCoeff_smul] }
  map_add' h₁ h₂ := by
    ext F; simp [apolarAct_add_left]
  map_smul' c h := by
    ext F; simp [apolarAct_smul_left, MvPolynomial.constantCoeff_smul]

lemma apolarPairing_symm [Fintype ι] [DecidableEq ι] {d : ℕ}
    (h F : MvPolynomial.homogeneousSubmodule ι K d) :
    apolarPairing K ι d h F = apolarPairing K ι d F h := by
  change MvPolynomial.constantCoeff (apolarAct h.1 F.1) =
    MvPolynomial.constantCoeff (apolarAct F.1 h.1)
  have hh := (MvPolynomial.mem_homogeneousSubmodule d h.1).mp h.2
  have hF := (MvPolynomial.mem_homogeneousSubmodule d F.1).mp F.2
  conv_lhs => rw [h.1.as_sum, F.1.as_sum]
  conv_rhs => rw [F.1.as_sum, h.1.as_sum]
  simp only [apolarAct_sum_left, apolarAct_sum_right, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α hα => Finset.sum_congr rfl fun β hβ => ?_
  have hαd := hh (MvPolynomial.mem_support_iff.mp hα)
  have hβd := hF (MvPolynomial.mem_support_iff.mp hβ)
  have h1 : MvPolynomial.monomial α (h.1.coeff α) =
      h.1.coeff α • MvPolynomial.monomial α (1 : K) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  have h2 : MvPolynomial.monomial β (F.1.coeff β) =
      F.1.coeff β • MvPolynomial.monomial β (1 : K) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [h1, h2, apolarAct_smul_left, apolarAct_smul_right, apolarAct_smul_left,
      apolarAct_smul_right]
  simp only [MvPolynomial.constantCoeff_smul, smul_eq_mul]
  rw [constantCoeff_apolarAct_monomial_same_deg hαd hβd,
      constantCoeff_apolarAct_monomial_same_deg hβd hαd]
  by_cases hab : α = β
  · subst hab; ring
  · simp [hab, Ne.symm hab]

lemma apolarAct_eq_zero_of_all_deg_eq_zero [Fintype ι] [DecidableEq ι] [CharZero K]
    {d : ℕ} {F : MvPolynomial ι K} (hF : F.IsHomogeneous d)
    (hzero : ∀ h : MvPolynomial ι K, h.IsHomogeneous d → apolarAct h F = 0) :
    F = 0 := by
  ext β
  change F.coeff β = 0
  by_contra hne
  have hβd := hF hne
  have hmon : (MvPolynomial.monomial β (1 : K)).IsHomogeneous d :=
    isHomogeneous_monomial_of_weight β 1 hβd
  have hz := congrArg MvPolynomial.constantCoeff (hzero _ hmon)
  rw [map_zero] at hz
  conv_lhs at hz => rw [F.as_sum]
  rw [apolarAct_sum_right, map_sum] at hz
  have hterm : ∑ γ ∈ F.support,
      MvPolynomial.constantCoeff (apolarAct (MvPolynomial.monomial β (1 : K))
        (MvPolynomial.monomial γ (F.coeff γ))) =
      F.coeff β * ∏ a : ι, ((β a).factorial : K) := by
    rw [Finset.sum_eq_single β]
    · have h1 : MvPolynomial.monomial β (F.coeff β) =
          F.coeff β • MvPolynomial.monomial β (1 : K) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [h1, apolarAct_smul_right, MvPolynomial.constantCoeff_smul, smul_eq_mul,
          constantCoeff_apolarAct_monomial_same_deg hβd hβd]
      simp
    · intro γ hγ hγne
      have hγd := hF (MvPolynomial.mem_support_iff.mp hγ)
      have h1 : MvPolynomial.monomial γ (F.coeff γ) =
          F.coeff γ • MvPolynomial.monomial γ (1 : K) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [h1, apolarAct_smul_right, MvPolynomial.constantCoeff_smul, smul_eq_mul,
          constantCoeff_apolarAct_monomial_same_deg hβd hγd]
      simp [Ne.symm hγne]
    · intro hnot
      exact absurd (MvPolynomial.mem_support_iff.mpr hne) hnot
  rw [hterm] at hz
  have hfac : (∏ a : ι, ((β a).factorial : K)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun a _ => ?_
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact mul_ne_zero hne hfac hz

lemma apolarPairing_nondegenerate_right [Fintype ι] [DecidableEq ι] [CharZero K] {d : ℕ}
    (F : MvPolynomial.homogeneousSubmodule ι K d)
    (h : ∀ h' : MvPolynomial.homogeneousSubmodule ι K d, apolarPairing K ι d h' F = 0) :
    F = 0 := by
  apply Subtype.ext
  apply apolarAct_eq_zero_of_all_deg_eq_zero ((MvPolynomial.mem_homogeneousSubmodule d F.1).mp F.2)
  intro g hg
  have h1 := h ⟨g, (MvPolynomial.mem_homogeneousSubmodule d g).mpr hg⟩
  rw [apolarAct_eq_C_constantCoeff hg ((MvPolynomial.mem_homogeneousSubmodule d F.1).mp F.2)]
  change MvPolynomial.constantCoeff (apolarAct g F.1) = 0 at h1
  rw [h1, map_zero]

lemma apolarPairing_nondegenerate_left [Fintype ι] [DecidableEq ι] [CharZero K] {d : ℕ}
    (h : MvPolynomial.homogeneousSubmodule ι K d)
    (hF : ∀ F : MvPolynomial.homogeneousSubmodule ι K d, apolarPairing K ι d h F = 0) :
    h = 0 := by
  apply apolarPairing_nondegenerate_right
  intro F
  rw [apolarPairing_symm]
  exact hF F

/-- Apolarity criterion for a homogeneous ideal `I` and homogeneous form `F` of degree `d`:
`IsApolar I F ↔ ∀ h ∈ I_d, apolarAct h F = 0`. -/
theorem isApolar_iff_deg [Fintype ι] [DecidableEq ι] [CharZero K]
    {I : Ideal (MvPolynomial ι K)} (hI : IsHomogeneousIdeal I)
    {d : ℕ} {F : MvPolynomial ι K} (hF : F.IsHomogeneous d) :
    IsApolar I F ↔ ∀ h ∈ I, h.IsHomogeneous d → apolarAct h F = 0 := by
  constructor
  · intro hap h hh _
    exact hap h hh
  · intro hdeg h hh
    rw [← MvPolynomial.sum_homogeneousComponent h, apolarAct_sum_left]
    refine Finset.sum_eq_zero fun a _ => ?_
    have haI : MvPolynomial.homogeneousComponent a h ∈ I := hI h hh a
    have haH : (MvPolynomial.homogeneousComponent a h).IsHomogeneous a :=
      MvPolynomial.homogeneousComponent_isHomogeneous a h
    by_cases hle : a ≤ d
    · apply apolarAct_eq_zero_of_all_deg_eq_zero (apolarAct_isHomogeneous haH hF)
      intro g hg
      rw [← apolarAct_mul]
      have hgd : (g * MvPolynomial.homogeneousComponent a h).IsHomogeneous d := by
        have hmul := hg.mul haH
        rwa [Nat.sub_add_cancel hle] at hmul
      exact hdeg _ (I.mul_mem_left g haI) hgd
    · exact apolarAct_eq_zero_of_lt haH hF (Nat.lt_of_not_ge hle)

/-- `homogeneousSubmodule ι K d` is finite-dimensional over `K` when `ι` is finite. -/
instance finiteDimensional_homogeneousSubmodule [Fintype ι] [DecidableEq ι] (d : ℕ) :
    FiniteDimensional K (MvPolynomial.homogeneousSubmodule ι K d) := by
  let S : Finset (ι →₀ ℕ) :=
    (Finset.univ.image fun f : ι → Fin (d + 1) => Finsupp.equivFunOnFinite.symm (fun a => (f a).val))
      |>.filter fun α => Finsupp.weight (R := ℕ) (1 : ι → ℕ) α = d
  refine Module.Finite.of_surjective
    (Fintype.linearCombination K fun α : S =>
      (⟨MvPolynomial.monomial α.1 (1 : K),
        (MvPolynomial.mem_homogeneousSubmodule d _).mpr
          (isHomogeneous_monomial_of_weight α.1 1 (Finset.mem_filter.mp α.2).2)⟩ :
        MvPolynomial.homogeneousSubmodule ι K d)) ?_
  intro ⟨f, hf⟩
  have hfh := (MvPolynomial.mem_homogeneousSubmodule d f).mp hf
  refine ⟨fun α => f.coeff α.1, ?_⟩
  apply Subtype.ext
  simp only [Fintype.linearCombination_apply, AddSubmonoidClass.coe_finsetSum,
    SetLike.val_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [Finset.sum_coe_sort S (fun α => MvPolynomial.monomial α (f.coeff α))]
  symm
  conv_lhs => rw [f.as_sum]
  refine Finset.sum_subset (fun β hβ => ?_) (fun β _ hβ => ?_)
  · have hβd := hfh (MvPolynomial.mem_support_iff.mp hβ)
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ?_, hβd⟩
    rw [finsupp_weight_one_eq_sum] at hβd
    refine ⟨fun a => ⟨β a, Nat.lt_succ_of_le ?_⟩, Finset.mem_univ _, ?_⟩
    · rw [← hβd]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    · ext a; rfl
  · rw [MvPolynomial.notMem_support_iff.mp hβ, map_zero]

/-- Diagonal rescaling automorphism `X a ↦ C (c a) * X a` for `c : ι → K`. -/
noncomputable def diagScale (c : ι → K) : MvPolynomial ι K →ₐ[K] MvPolynomial ι K :=
  MvPolynomial.aeval fun a => MvPolynomial.C (c a) * MvPolynomial.X a

lemma diagScale_monomial [Fintype ι] [DecidableEq ι] (c : ι → K) (α : ι →₀ ℕ) (r : K) :
    diagScale c (MvPolynomial.monomial α r) =
      MvPolynomial.monomial α (r * ∏ a : ι, (c a) ^ (α a)) := by
  unfold diagScale
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  have hprod :
      (∏ a ∈ α.support, (MvPolynomial.C (c a) * MvPolynomial.X a) ^ (α a)) =
        MvPolynomial.C (∏ a : ι, (c a) ^ (α a)) * MvPolynomial.monomial α 1 := by
    rw [Finset.prod_congr rfl (fun a _ => mul_pow _ _ _), Finset.prod_mul_distrib]
    have hC : (∏ a ∈ α.support, (MvPolynomial.C (σ := ι) (c a)) ^ α a) =
        MvPolynomial.C (σ := ι) (∏ a : ι, c a ^ α a) := by
      simp only [← map_pow, ← map_prod]
      congr 1
      refine Finset.prod_subset (Finset.subset_univ _) fun a _ ha => ?_
      rw [Finsupp.notMem_support_iff.mp ha, pow_zero]
    rw [hC]
    congr 1
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
  rw [hprod, ← mul_assoc, ← map_mul, MvPolynomial.C_mul_monomial, mul_one]

lemma diagScale_comp (c₁ c₂ : ι → K) :
    (diagScale c₁).comp (diagScale c₂) = diagScale (fun a => c₁ a * c₂ a) := by
  apply MvPolynomial.algHom_ext
  intro a
  simp only [AlgHom.comp_apply, diagScale, MvPolynomial.aeval_X, map_mul,
    MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  ring

lemma diagScale_one : diagScale (fun _ : ι => (1 : K)) = AlgHom.id K (MvPolynomial ι K) := by
  apply MvPolynomial.algHom_ext
  intro a
  simp [diagScale]

/-- Invertible diagonal rescaling `AlgEquiv` for `∀ a, c a ≠ 0`. -/
noncomputable def diagScaleEquiv (c : ι → K) (hc : ∀ a, c a ≠ 0) :
    MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K :=
  AlgEquiv.ofAlgHom (diagScale c) (diagScale (fun a => (c a)⁻¹))
    (by
      rw [diagScale_comp]
      have h1 : (fun a => c a * (c a)⁻¹) = (fun _ => (1 : K)) :=
        funext fun a => mul_inv_cancel₀ (hc a)
      rw [h1, diagScale_one])
    (by
      rw [diagScale_comp]
      have h1 : (fun a => (c a)⁻¹ * c a) = (fun _ => (1 : K)) :=
        funext fun a => inv_mul_cancel₀ (hc a)
      rw [h1, diagScale_one])

lemma apolarAct_diagScale [Fintype ι] [DecidableEq ι]
    (c : ι → K) (hc : ∀ a, c a ≠ 0) (h F : MvPolynomial ι K) :
    apolarAct (diagScale (fun a => (c a)⁻¹) h) (diagScale c F) =
      diagScale c (apolarAct h F) := by
  conv_lhs => rw [h.as_sum, F.as_sum]
  conv_rhs => rw [h.as_sum, F.as_sum]
  simp only [map_sum, apolarAct_sum_left, apolarAct_sum_right]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
  rw [diagScale_monomial, diagScale_monomial, apolarAct_monomial_left, apolarAct_monomial_left,
      apolarMonomial_monomial, apolarMonomial_monomial]
  split_ifs with hle
  · rw [MvPolynomial.smul_monomial, MvPolynomial.smul_monomial, diagScale_monomial]
    simp only [smul_eq_mul]
    congr 1
    have hpow :
        (∏ a : ι, (c a)⁻¹ ^ α a) * (∏ a : ι, (c a) ^ β a) =
          ∏ a : ι, (c a) ^ ((β - α) a) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ => ?_
      simp only [Finsupp.coe_tsub, Pi.sub_apply]
      rw [inv_pow, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ (hc a)), ← pow_add,
          Nat.add_sub_cancel' (hle a)]
    calc
      (h.coeff α * ∏ a : ι, (c a)⁻¹ ^ α a) *
          (F.coeff β * (∏ a : ι, c a ^ β a) * ∏ a : ι, ((β a).descFactorial (α a) : K))
          = h.coeff α * (F.coeff β * ∏ a : ι, ((β a).descFactorial (α a) : K)) *
              ((∏ a : ι, (c a)⁻¹ ^ α a) * (∏ a : ι, c a ^ β a)) := by ring
      _ = h.coeff α * (F.coeff β * ∏ a : ι, ((β a).descFactorial (α a) : K)) *
            ∏ a : ι, c a ^ (β - α) a := by rw [hpow]
  · simp

lemma eval_diagScale (c v : ι → K) (f : MvPolynomial ι K) :
    MvPolynomial.eval v (diagScale c f) = MvPolynomial.eval (fun a => c a * v a) f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [diagScale]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p a hp =>
    rw [map_mul, map_mul, map_mul, hp]
    simp [diagScale]

lemma diagScale_isHomogeneous [Fintype ι] [DecidableEq ι] (c : ι → K) {d : ℕ}
    {f : MvPolynomial ι K} (hf : f.IsHomogeneous d) : (diagScale c f).IsHomogeneous d := by
  rw [f.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun α hα => ?_
  rw [diagScale_monomial]
  exact isHomogeneous_monomial_of_weight α _ (hf (MvPolynomial.mem_support_iff.mp hα))

lemma diagScale_homogeneousComponent [Fintype ι] [DecidableEq ι]
    (c : ι → K) (j : ℕ) (f : MvPolynomial ι K) :
    diagScale c (MvPolynomial.homogeneousComponent j f) =
      MvPolynomial.homogeneousComponent j (diagScale c f) := by
  ext α
  rw [MvPolynomial.coeff_homogeneousComponent]
  have hcoeff : ∀ g : MvPolynomial ι K, (diagScale c g).coeff α = g.coeff α * ∏ a : ι, c a ^ α a := by
    intro g
    conv_lhs => rw [g.as_sum]
    rw [map_sum, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single α]
    · rw [diagScale_monomial, MvPolynomial.coeff_monomial]; simp
    · intro β _ hβα
      rw [diagScale_monomial, MvPolynomial.coeff_monomial]; simp [hβα]
    · intro hnot
      simp [MvPolynomial.notMem_support_iff.mp hnot]
  rw [hcoeff, hcoeff, MvPolynomial.coeff_homogeneousComponent]
  split_ifs <;> simp

end ApolarCalculus

/-! ### Part 2: Linear Non-Zerodivisor, Homogenization, Dehomogenization, and Local Duality -/

section LinearNzdAndHomog

variable {K : Type u} [Field K] {ι : Type v}

/-- Over an infinite field `K`, a finite collection of proper subspaces cannot cover a vector space. -/
lemma exists_notMem_biUnion_proper_subspaces [CharZero K] {V : Type*}
    [AddCommGroup V] [Module K V]
    (S : Finset (Submodule K V)) (hS : ∀ W ∈ S, W ≠ ⊤) :
    ∃ v : V, ∀ W ∈ S, v ∉ W := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert W S hW ih =>
    obtain ⟨u, hu⟩ := ih (fun W' hW' => hS W' (Finset.mem_insert_of_mem hW'))
    have hWne : W ≠ ⊤ := hS W (Finset.mem_insert_self W S)
    have ⟨w, hw⟩ : ∃ w : V, w ∉ W := by
      by_contra hall
      push Not at hall
      exact hWne (eq_top_iff.mpr fun x _ => hall x)
    by_cases huW : u ∉ W
    · refine ⟨u, fun W' hW' => ?_⟩
      rcases Finset.mem_insert.mp hW' with rfl | hmem
      · exact huW
      · exact hu W' hmem
    · push Not at huW
      -- For each W' ∈ S, at most one scalar c satisfies w + c • u ∈ W'.
      let bad : Finset K :=
        S.biUnion fun W' =>
          if h : ∃ c : K, w + c • u ∈ W' then {Classical.choose h} else ∅
      obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset bad
      refine ⟨w + c • u, fun W' hW' => ?_⟩
      rcases Finset.mem_insert.mp hW' with rfl | hmem
      · intro hwc
        have : w = (w + c • u) - c • u := by abel
        rw [this] at hw
        exact hw (Submodule.sub_mem W' hwc (W'.smul_mem c huW))
      · intro hwc
        have hex : ∃ c' : K, w + c' • u ∈ W' := ⟨c, hwc⟩
        set c₀ := Classical.choose hex
        have hc₀ : w + c₀ • u ∈ W' := Classical.choose_spec hex
        have hce : c = c₀ := by
          by_contra hne
          have hdiff : (c - c₀) • u ∈ W' := by
            have : (c - c₀) • u = (w + c • u) - (w + c₀ • u) := by
              rw [sub_smul]; abel
            rw [this]
            exact W'.sub_mem hwc hc₀
          have : u ∈ W' := by
            have h1 := W'.smul_mem (c - c₀)⁻¹ hdiff
            rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at h1
          exact hu W' hmem this
        apply hc
        rw [Finset.mem_biUnion]
        refine ⟨W', hmem, ?_⟩
        split_ifs
        exact Finset.mem_singleton.mpr hce

/-- Existence of a linear non-zerodivisor `y₀ ∈ R₁` on `R / I` avoiding any finite set of
proper subspaces of `R₁`, for any proper saturated homogeneous ideal `I`. -/
theorem exists_linear_nzd [Fintype ι] [DecidableEq ι] [CharZero K]
    {I : Ideal (MvPolynomial ι K)} (hIsat : IsSaturated I) (hIne : I ≠ ⊤)
    (extra : Finset (Submodule K (MvPolynomial.homogeneousSubmodule ι K 1)))
    (hextra : ∀ W ∈ extra, W ≠ ⊤) :
    ∃ y₀ : MvPolynomial.homogeneousSubmodule ι K 1,
      (∀ W ∈ extra, y₀ ∉ W) ∧ (∀ h : MvPolynomial ι K, y₀.1 * h ∈ I → h ∈ I) := by
  classical
  have : Nontrivial (MvPolynomial ι K ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hIne
  have hfin : (associatedPrimes (MvPolynomial ι K) (MvPolynomial ι K ⧸ I)).Finite :=
    associatedPrimes.finite (MvPolynomial ι K) (MvPolynomial ι K ⧸ I)
  let S_ass : Finset (Ideal (MvPolynomial ι K)) := hfin.toFinset
  let S_sub : Finset (Submodule K (MvPolynomial.homogeneousSubmodule ι K 1)) :=
    S_ass.image fun P =>
      (P.restrictScalars K).comap (MvPolynomial.homogeneousSubmodule ι K 1).subtype
  have hS : ∀ W ∈ S_sub ∪ extra, W ≠ ⊤ := by
    intro W hW
    rcases Finset.mem_union.mp hW with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨P, hP, rfl⟩
      have hPass : IsAssociatedPrime P (MvPolynomial ι K ⧸ I) :=
        hfin.mem_toFinset.mp hP
      intro htop
      rcases hPass.2 with ⟨x, hx⟩
      obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hh_not : h ∉ I := by
        intro hhI
        have hx0 : Ideal.Quotient.mk I h = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hhI
        rw [hx0] at hx
        have h1P : (1 : MvPolynomial ι K) ∈ P := by
          rw [hx]
          refine Ideal.mem_radical_iff.mpr ⟨1, ?_⟩
          rw [pow_one, Submodule.mem_colon_singleton]
          simp
        exact hPass.1.ne_top (Ideal.eq_top_of_isUnit_mem P h1P isUnit_one)
      apply hh_not
      apply hIsat h
      intro a
      have hXa1 : MvPolynomial.X a ∈ MvPolynomial.homogeneousSubmodule ι K 1 :=
        (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X K a)
      have hmem : (⟨MvPolynomial.X a, hXa1⟩ : MvPolynomial.homogeneousSubmodule ι K 1) ∈
          (P.restrictScalars K).comap (MvPolynomial.homogeneousSubmodule ι K 1).subtype := by
        rw [htop]; trivial
      have hXaP : MvPolynomial.X a ∈ P := hmem
      rw [hx, Ideal.mem_radical_iff] at hXaP
      rcases hXaP with ⟨t, ht⟩
      have ht' : (MvPolynomial.X a ^ t) • Ideal.Quotient.mk I h = 0 :=
        (Submodule.mem_bot _).mp (Submodule.mem_colon_singleton.mp ht)
      refine ⟨t, ?_⟩
      exact Ideal.Quotient.eq_zero_iff_mem.mp ht'
    · exact hextra W h2
  obtain ⟨y₀, hy₀⟩ := exists_notMem_biUnion_proper_subspaces (S_sub ∪ extra) hS
  refine ⟨y₀, fun W hW => hy₀ W (Finset.mem_union_right _ hW), ?_⟩
  intro h hyh
  by_contra hh_not
  have hxne : Ideal.Quotient.mk I h ≠ 0 := fun h0 =>
    hh_not (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hzd : y₀.1 ∈ {r : MvPolynomial ι K | ∃ x : MvPolynomial ι K ⧸ I, x ≠ 0 ∧ r • x = 0} := by
    refine ⟨Ideal.Quotient.mk I h, hxne, ?_⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hyh
  rw [← biUnion_associatedPrimes_eq_zero_divisors (R := MvPolynomial ι K)
      (M := MvPolynomial ι K ⧸ I)] at hzd
  rcases Set.mem_iUnion₂.mp hzd with ⟨P, hP, hyP⟩
  have hPS : P ∈ S_ass := hfin.mem_toFinset.mpr hP
  have hWS : (P.restrictScalars K).comap (MvPolynomial.homogeneousSubmodule ι K 1).subtype ∈
      S_sub ∪ extra := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hPS)
  exact hy₀ _ hWS hyP

/-- Degree-`N` homogenization of `f` with respect to a linear form `y₀ ∈ R₁`. -/
noncomputable def homogDeg (y₀ : MvPolynomial ι K) (N : ℕ) (f : MvPolynomial ι K) :
    MvPolynomial ι K :=
  ∑ j ∈ Finset.range (N + 1), y₀ ^ (N - j) * MvPolynomial.homogeneousComponent j f

lemma homogDeg_add (y₀ : MvPolynomial ι K) (N : ℕ) (f g : MvPolynomial ι K) :
    homogDeg y₀ N (f + g) = homogDeg y₀ N f + homogDeg y₀ N g := by
  unfold homogDeg
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_add, mul_add]

lemma homogDeg_of_isHomogeneous {y₀ : MvPolynomial ι K} {d N : ℕ} {f : MvPolynomial ι K}
    (hf : f.IsHomogeneous d) (hdN : d ≤ N) :
    homogDeg y₀ N f = y₀ ^ (N - d) * f := by
  unfold homogDeg
  rw [Finset.sum_eq_single d]
  · rw [MvPolynomial.homogeneousComponent_eq_self hf]
  · intro j _ hjd
    rw [MvPolynomial.homogeneousComponent_of_mem ((MvPolynomial.mem_homogeneousSubmodule d f).mpr hf)]
    simp [hjd]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hdN)) hnot

lemma homogDeg_mem_ideal_of_isHomogeneous {I : Ideal (MvPolynomial ι K)}
    (hI : IsHomogeneousIdeal I) (y₀ : MvPolynomial ι K) (N : ℕ)
    {u : MvPolynomial ι K} (hu : u ∈ I) :
    homogDeg y₀ N u ∈ I := by
  unfold homogDeg
  refine I.sum_mem fun j _ => I.mul_mem_left _ (hI u hu j)

lemma homogeneousComponent_mul_linear [Fintype ι] [DecidableEq ι]
    {y₀ : MvPolynomial ι K} (hy₀ : y₀.IsHomogeneous 1)
    (v : MvPolynomial ι K) (j : ℕ) :
    MvPolynomial.homogeneousComponent j (y₀ * v) =
      if j = 0 then 0 else y₀ * MvPolynomial.homogeneousComponent (j - 1) v := by
  have hv_sum : y₀ * v = ∑ i ∈ Finset.range (v.totalDegree + 1),
      y₀ * MvPolynomial.homogeneousComponent i v := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent v]
    rw [Finset.mul_sum]
  rw [hv_sum, map_sum]
  split_ifs with hj0
  · subst hj0
    refine Finset.sum_eq_zero fun i _ => ?_
    have hdeg : (y₀ * MvPolynomial.homogeneousComponent i v).IsHomogeneous (1 + i) :=
      hy₀.mul (MvPolynomial.homogeneousComponent_isHomogeneous i v)
    rw [MvPolynomial.homogeneousComponent_of_mem
        ((MvPolynomial.mem_homogeneousSubmodule (1 + i) _).mpr hdeg)]
    have hne : (0 : ℕ) ≠ 1 + i := by omega
    simp [hne]
  · have hjm : j - 1 + 1 = j := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj0)
    by_cases hlt : j - 1 < v.totalDegree + 1
    · rw [Finset.sum_eq_single (j - 1)]
      · have hdeg : (y₀ * MvPolynomial.homogeneousComponent (j - 1) v).IsHomogeneous j := by
          have := hy₀.mul (MvPolynomial.homogeneousComponent_isHomogeneous (j - 1) v)
          rwa [add_comm, hjm] at this
        exact MvPolynomial.homogeneousComponent_eq_self hdeg
      · intro i _ hij
        have hdeg : (y₀ * MvPolynomial.homogeneousComponent i v).IsHomogeneous (1 + i) :=
          hy₀.mul (MvPolynomial.homogeneousComponent_isHomogeneous i v)
        rw [MvPolynomial.homogeneousComponent_of_mem
            ((MvPolynomial.mem_homogeneousSubmodule (1 + i) _).mpr hdeg)]
        have hne : j ≠ 1 + i := by omega
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
    · have hzero : MvPolynomial.homogeneousComponent (j - 1) v = 0 :=
        MvPolynomial.homogeneousComponent_eq_zero (j - 1) v (by omega)
      rw [hzero, mul_zero]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' : i < v.totalDegree + 1 := Finset.mem_range.mp hi
      have hdeg : (y₀ * MvPolynomial.homogeneousComponent i v).IsHomogeneous (1 + i) :=
        hy₀.mul (MvPolynomial.homogeneousComponent_isHomogeneous i v)
      rw [MvPolynomial.homogeneousComponent_of_mem
          ((MvPolynomial.mem_homogeneousSubmodule (1 + i) _).mpr hdeg)]
      have hne : j ≠ 1 + i := by omega
      simp [hne]

lemma homogDeg_mul_sub_one [Fintype ι] [DecidableEq ι]
    {y₀ : MvPolynomial ι K} (hy₀ : y₀.IsHomogeneous 1)
    {v : MvPolynomial ι K} {N : ℕ} (hN : v.totalDegree + 1 ≤ N) :
    homogDeg y₀ N ((y₀ - 1) * v) = 0 := by
  have hsub : (y₀ - 1) * v = y₀ * v - v := by ring
  rw [hsub]
  unfold homogDeg
  have hterm : ∀ j ∈ Finset.range (N + 1),
      y₀ ^ (N - j) * MvPolynomial.homogeneousComponent j (y₀ * v - v) =
        (if j = 0 then 0 else y₀ ^ (N - (j - 1)) * MvPolynomial.homogeneousComponent (j - 1) v) -
          y₀ ^ (N - j) * MvPolynomial.homogeneousComponent j v := by
    intro j hj
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [map_sub, mul_sub, homogeneousComponent_mul_linear hy₀ v j]
    split_ifs with hj0
    · simp
    · congr 1
      have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
      have hpow : y₀ ^ (N - j) * y₀ = y₀ ^ (N - (j - 1)) := by
        rw [← pow_succ]
        congr 1
        omega
      rw [← mul_assoc, hpow]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  have h1 : (∑ j ∈ Finset.range (N + 1),
      if j = 0 then (0 : MvPolynomial ι K)
      else y₀ ^ (N - (j - 1)) * MvPolynomial.homogeneousComponent (j - 1) v) =
      ∑ j ∈ Finset.range N, y₀ ^ (N - j) * MvPolynomial.homogeneousComponent j v := by
    rw [Finset.sum_range_succ']
    simp
  rw [h1, Finset.sum_range_succ]
  have htop : MvPolynomial.homogeneousComponent N v = 0 :=
    MvPolynomial.homogeneousComponent_eq_zero N v (by omega)
  simp [htop]

/-- Golden homogenization lemma: if `I` is homogeneous and `y₀ ∈ R₁` is a non-zerodivisor on
`R / I`, then any homogeneous `f ∈ I ⊔ (y₀ - 1)` already lies in `I`. -/
theorem mem_ideal_of_mem_sup_span_sub_one [Fintype ι] [DecidableEq ι]
    {I : Ideal (MvPolynomial ι K)} (hI : IsHomogeneousIdeal I)
    {y₀ : MvPolynomial ι K} (hy₀ : y₀.IsHomogeneous 1)
    (hnzd : ∀ h : MvPolynomial ι K, y₀ * h ∈ I → h ∈ I)
    {d : ℕ} {f : MvPolynomial ι K} (hf : f.IsHomogeneous d)
    (hmem : f ∈ I ⊔ Ideal.span ({y₀ - 1} : Set (MvPolynomial ι K))) :
    f ∈ I := by
  rw [Submodule.mem_sup] at hmem
  rcases hmem with ⟨u, hu, w, hw, hsum⟩
  rw [Ideal.mem_span_singleton] at hw
  rcases hw with ⟨v, rfl⟩
  set N := max d (v.totalDegree + 1)
  have h1 : homogDeg y₀ N f = homogDeg y₀ N u + homogDeg y₀ N ((y₀ - 1) * v) := by
    rw [← hsum, homogDeg_add]
  rw [homogDeg_of_isHomogeneous hf (le_max_left _ _),
      homogDeg_mul_sub_one hy₀ (le_max_right _ _), add_zero] at h1
  have hpow : y₀ ^ (N - d) * f ∈ I := by
    have h1' : y₀ ^ (N - d) * f = homogDeg y₀ N u := h1
    rw [h1']
    exact homogDeg_mem_ideal_of_isHomogeneous hI y₀ N hu
  have hcancel : ∀ k : ℕ, y₀ ^ k * f ∈ I → f ∈ I := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      rw [pow_succ', mul_assoc] at hk
      exact ih (hnzd _ hk)
  exact hcancel (N - d) hpow

/-- Multiplication by a linear non-zerodivisor `y₀` injects `(R / I)_j` into `(R / I)_{j + 1}`. -/
lemma hilbertFn_le_succ_of_nzd [Fintype ι] [DecidableEq ι]
    {I : Ideal (MvPolynomial ι K)} {y₀ : MvPolynomial ι K} (hy₀ : y₀.IsHomogeneous 1)
    (hnzd : ∀ h : MvPolynomial ι K, y₀ * h ∈ I → h ∈ I) (j : ℕ) :
    hilbertFn I j ≤ hilbertFn I (j + 1) := by
  let mulY : MvPolynomial.homogeneousSubmodule ι K j →ₗ[K]
      MvPolynomial.homogeneousSubmodule ι K (j + 1) :=
    { toFun := fun f => ⟨y₀ * f.1, (MvPolynomial.mem_homogeneousSubmodule (j + 1) _).mpr
        (by have := hy₀.mul ((MvPolynomial.mem_homogeneousSubmodule j f.1).mp f.2)
            rwa [add_comm] at this)⟩
      map_add' := fun f g => Subtype.ext (mul_add y₀ f.1 g.1)
      map_smul' := fun c f => Subtype.ext (mul_smul_comm c y₀ f.1) }
  let mapQ : ((MvPolynomial.homogeneousSubmodule ι K j) ⧸ idealDeg I j) →ₗ[K]
      ((MvPolynomial.homogeneousSubmodule ι K (j + 1)) ⧸ idealDeg I (j + 1)) :=
    Submodule.mapQ (idealDeg I j) (idealDeg I (j + 1)) mulY (fun f hf => I.mul_mem_left y₀ hf)
  have hinj : Function.Injective mapQ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have h0 : Submodule.Quotient.mk (p := idealDeg I (j + 1)) (mulY f) = 0 := hx
    rw [Submodule.Quotient.mk_eq_zero] at h0
    exact (Submodule.Quotient.mk_eq_zero _).mpr (hnzd f.1 h0)
  exact LinearMap.finrank_le_finrank_of_injective hinj

lemma hilbertFn_mono_of_nzd [Fintype ι] [DecidableEq ι]
    {I : Ideal (MvPolynomial ι K)} {y₀ : MvPolynomial ι K} (hy₀ : y₀.IsHomogeneous 1)
    (hnzd : ∀ h : MvPolynomial ι K, y₀ * h ∈ I → h ∈ I) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    hilbertFn I j₁ ≤ hilbertFn I j₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (hilbertFn_le_succ_of_nzd hy₀ hnzd _)

/-- Exact characterization of `schemeLen I` for `IsZeroDimScheme I`. -/
lemma schemeLen_eq_of_eventually [Fintype ι] [DecidableEq ι]
    {I : Ideal (MvPolynomial ι K)} {L N : ℕ} (hL : 0 < L)
    (hevent : ∀ j : ℕ, N ≤ j → hilbertFn I j = L) :
    schemeLen I = L := by
  have hmem : L ∈ {M : ℕ | 0 < M ∧ ∃ N' : ℕ, ∀ j : ℕ, N' ≤ j → hilbertFn I j = M} :=
    ⟨hL, N, hevent⟩
  have huniq : ∀ M ∈ {M : ℕ | 0 < M ∧ ∃ N' : ℕ, ∀ j : ℕ, N' ≤ j → hilbertFn I j = M}, M = L := by
    rintro M ⟨_, N', hN'⟩
    have h1 := hevent (max N N') (le_max_left _ _)
    have h2 := hN' (max N N') (le_max_right _ _)
    omega
  exact huniq _ (Nat.sInf_mem ⟨L, hmem⟩)

lemma schemeLen_pos [Fintype ι] [DecidableEq ι]
    {I : Ideal (MvPolynomial ι K)} (hI : IsZeroDimScheme I) :
    0 < schemeLen I ∧ ∃ N : ℕ, ∀ j : ℕ, N ≤ j → hilbertFn I j = schemeLen I := by
  rcases hI.2.2 with ⟨L, N, hL, hevent⟩
  rw [schemeLen_eq_of_eventually hL hevent]
  exact ⟨hL, N, hevent⟩

lemma isZeroDimScheme_ne_top [Fintype ι] [DecidableEq ι]
    {I : Ideal (MvPolynomial ι K)} (hI : IsZeroDimScheme I) : I ≠ ⊤ := by
  intro htop
  obtain ⟨hpos, N, hN⟩ := schemeLen_pos hI
  have h0 : hilbertFn I N = 0 := by
    have hdeg : idealDeg I N = ⊤ := by
      ext f; simp [idealDeg, htop]
    unfold hilbertFn
    rw [hdeg]
    exact Module.finrank_zero_of_subsingleton
  have := hN N le_rfl
  omega

lemma hilbertFn_le_schemeLen [Fintype ι] [DecidableEq ι] [CharZero K]
    {I : Ideal (MvPolynomial ι K)} (hI : IsZeroDimScheme I) (j : ℕ) :
    hilbertFn I j ≤ schemeLen I := by
  obtain ⟨y₀, _, hnzd⟩ := exists_linear_nzd hI.2.1 (isZeroDimScheme_ne_top hI) ∅ (by simp)
  obtain ⟨_, N, hN⟩ := schemeLen_pos hI
  have hy₀ := (MvPolynomial.mem_homogeneousSubmodule 1 y₀.1).mp y₀.2
  calc
    hilbertFn I j ≤ hilbertFn I (max j N) := hilbertFn_mono_of_nzd hy₀ hnzd (le_max_left _ _)
    _ = schemeLen I := hN (max j N) (le_max_right _ _)

lemma schemeReg_spec [Fintype ι] [DecidableEq ι]
    {I : Ideal (MvPolynomial ι K)} (hI : IsZeroDimScheme I) :
    hilbertFn I (schemeReg I) = schemeLen I ∧
      ∀ j : ℕ, hilbertFn I j = schemeLen I → schemeReg I ≤ j := by
  obtain ⟨_, N, hN⟩ := schemeLen_pos hI
  have hne : {i : ℕ | hilbertFn I i = schemeLen I}.Nonempty := ⟨N, hN N le_rfl⟩
  exact ⟨Nat.sInf_mem hne, fun j hj => Nat.sInf_le hj⟩

/-- Equal-length inclusion of `0`-dimensional saturated ideals forces equality. -/
theorem eq_of_le_of_schemeLen_eq [Fintype ι] [DecidableEq ι] [CharZero K]
    {I₁ I₂ : Ideal (MvPolynomial ι K)}
    (hI₁ : IsZeroDimScheme I₁) (hI₂ : IsZeroDimScheme I₂)
    (hle : I₁ ≤ I₂) (hlen : schemeLen I₁ = schemeLen I₂) :
    I₁ = I₂ := by
  obtain ⟨y₀, _, hnzd₁⟩ := exists_linear_nzd hI₁.2.1 (isZeroDimScheme_ne_top hI₁) ∅ (by simp)
  have hy₀ := (MvPolynomial.mem_homogeneousSubmodule 1 y₀.1).mp y₀.2
  obtain ⟨_, N₁, hN₁⟩ := schemeLen_pos hI₁
  obtain ⟨_, N₂, hN₂⟩ := schemeLen_pos hI₂
  let N := max N₁ N₂
  have hdeg_eq : idealDeg I₁ N = idealDeg I₂ N := by
    have hsub : idealDeg I₁ N ≤ idealDeg I₂ N := fun f hf => hle hf
    have hfin₁ := Submodule.finrank_quotient_add_finrank (idealDeg I₁ N)
    have hfin₂ := Submodule.finrank_quotient_add_finrank (idealDeg I₂ N)
    have hq₁ : Module.finrank K ((MvPolynomial.homogeneousSubmodule ι K N) ⧸ idealDeg I₁ N) =
        schemeLen I₁ := hN₁ N (le_max_left _ _)
    have hq₂ : Module.finrank K ((MvPolynomial.homogeneousSubmodule ι K N) ⧸ idealDeg I₂ N) =
        schemeLen I₂ := hN₂ N (le_max_right _ _)
    have hfeq : Module.finrank K (idealDeg I₁ N) = Module.finrank K (idealDeg I₂ N) := by omega
    exact Submodule.eq_of_le_of_finrank_eq hsub hfeq
  apply le_antisymm hle
  intro f hf₂
  rw [← MvPolynomial.sum_homogeneousComponent f]
  refine I₁.sum_mem fun j _ => ?_
  have hfj₂ : MvPolynomial.homogeneousComponent j f ∈ I₂ := hI₂.1 f hf₂ j
  have hfjH : (MvPolynomial.homogeneousComponent j f).IsHomogeneous j :=
    MvPolynomial.homogeneousComponent_isHomogeneous j f
  by_cases hjN : j ≤ N
  · have hmulH : (y₀.1 ^ (N - j) * MvPolynomial.homogeneousComponent j f).IsHomogeneous N := by
      have := (hy₀.pow (N - j)).mul hfjH
      rwa [one_mul, Nat.sub_add_cancel hjN] at this
    have hmul₂ : (⟨y₀.1 ^ (N - j) * MvPolynomial.homogeneousComponent j f,
        (MvPolynomial.mem_homogeneousSubmodule N _).mpr hmulH⟩ :
        MvPolynomial.homogeneousSubmodule ι K N) ∈ idealDeg I₂ N := I₂.mul_mem_left _ hfj₂
    rw [← hdeg_eq] at hmul₂
    have hcancel : ∀ t : ℕ, y₀.1 ^ t * MvPolynomial.homogeneousComponent j f ∈ I₁ →
        MvPolynomial.homogeneousComponent j f ∈ I₁ := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        intro ht
        rw [pow_succ', mul_assoc] at ht
        exact ih (hnzd₁ _ ht)
    exact hcancel (N - j) hmul₂
  · -- For j > N, hilbertFn I₁ j = schemeLen I₁ = schemeLen I₂ = hilbertFn I₂ j directly!
    have hdeg_eq_j : idealDeg I₁ j = idealDeg I₂ j := by
      have hsub : idealDeg I₁ j ≤ idealDeg I₂ j := fun g hg => hle hg
      have hfin₁ := Submodule.finrank_quotient_add_finrank (idealDeg I₁ j)
      have hfin₂ := Submodule.finrank_quotient_add_finrank (idealDeg I₂ j)
      have hq₁ : Module.finrank K ((MvPolynomial.homogeneousSubmodule ι K j) ⧸ idealDeg I₁ j) =
          schemeLen I₁ := hN₁ j (le_trans (le_max_left _ _) (le_of_not_ge hjN))
      have hq₂ : Module.finrank K ((MvPolynomial.homogeneousSubmodule ι K j) ⧸ idealDeg I₂ j) =
          schemeLen I₂ := hN₂ j (le_trans (le_max_right _ _) (le_of_not_ge hjN))
      have hfeq : Module.finrank K (idealDeg I₁ j) = Module.finrank K (idealDeg I₂ j) := by omega
      exact Submodule.eq_of_le_of_finrank_eq hsub hfeq
    have hmem₂ : (⟨MvPolynomial.homogeneousComponent j f,
        (MvPolynomial.mem_homogeneousSubmodule j _).mpr hfjH⟩ :
        MvPolynomial.homogeneousSubmodule ι K j) ∈ idealDeg I₂ j := hfj₂
    rw [← hdeg_eq_j] at hmem₂
    exact hmem₂

/-- Linear isomorphism `(R / I)_N ≃ₗ[K] R / (I ⊔ (y₀ - 1))` when `y₀ ∈ R₁` is a non-zerodivisor
on `R / I` and `hilbertFn I j = schemeLen I` for all `j ≥ N`. -/
noncomputable def dehomogEquiv [Fintype ι] [DecidableEq ι]
    {I : Ideal (MvPolynomial ι K)} (hI : IsZeroDimScheme I)
    {y₀ : MvPolynomial ι K} (hy₀ : y₀.IsHomogeneous 1)
    (hnzd : ∀ h : MvPolynomial ι K, y₀ * h ∈ I → h ∈ I)
    {N : ℕ} (hN : ∀ j : ℕ, N ≤ j → hilbertFn I j = schemeLen I) :
    ((MvPolynomial.homogeneousSubmodule ι K N) ⧸ idealDeg I N) ≃ₗ[K]
      (MvPolynomial ι K ⧸ (I ⊔ Ideal.span ({y₀ - 1} : Set (MvPolynomial ι K)))) := by
  let J := I ⊔ Ideal.span ({y₀ - 1} : Set (MvPolynomial ι K))
  let mkJ : MvPolynomial ι K →ₗ[K] (MvPolynomial ι K ⧸ J) := Ideal.Quotient.mkₐ K J |>.toLinearMap
  let toA : ((MvPolynomial.homogeneousSubmodule ι K N) ⧸ idealDeg I N) →ₗ[K]
      (MvPolynomial ι K ⧸ J) :=
    Submodule.liftQ (idealDeg I N) (mkJ.comp (MvPolynomial.homogeneousSubmodule ι K N).subtype)
      (fun f hf => by
        change Ideal.Quotient.mk J f.1 = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left hf))
  have hinj : Function.Injective toA := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hfJ : f.1 ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp hx
    have hfI : f.1 ∈ I :=
      mem_ideal_of_mem_sup_span_sub_one hI.1 hy₀ hnzd
        ((MvPolynomial.mem_homogeneousSubmodule N f.1).mp f.2) hfJ
    exact (Submodule.Quotient.mk_eq_zero _).mpr hfI
  -- Helper: multiplication by y₀ on (R/I)_j is surjective for j ≥ N.
  have hmul_surj : ∀ j : ℕ, N ≤ j →
      ∀ g ∈ MvPolynomial.homogeneousSubmodule ι K (j + 1),
        ∃ f ∈ MvPolynomial.homogeneousSubmodule ι K j, g - y₀ * f ∈ I := by
    intro j hj g hg
    let mulY : MvPolynomial.homogeneousSubmodule ι K j →ₗ[K]
        MvPolynomial.homogeneousSubmodule ι K (j + 1) :=
      { toFun := fun f => ⟨y₀ * f.1, (MvPolynomial.mem_homogeneousSubmodule (j + 1) _).mpr
          (by have := hy₀.mul ((MvPolynomial.mem_homogeneousSubmodule j f.1).mp f.2)
              rwa [add_comm] at this)⟩
        map_add' := fun f₁ f₂ => Subtype.ext (mul_add y₀ f₁.1 f₂.1)
        map_smul' := fun c f => Subtype.ext (mul_smul_comm c y₀ f.1) }
    let mapQ : ((MvPolynomial.homogeneousSubmodule ι K j) ⧸ idealDeg I j) →ₗ[K]
        ((MvPolynomial.homogeneousSubmodule ι K (j + 1)) ⧸ idealDeg I (j + 1)) :=
      Submodule.mapQ (idealDeg I j) (idealDeg I (j + 1)) mulY (fun f hf => I.mul_mem_left y₀ hf)
    have hminj : Function.Injective mapQ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      have h0 : Submodule.Quotient.mk (p := idealDeg I (j + 1)) (mulY f) = 0 := hx
      rw [Submodule.Quotient.mk_eq_zero] at h0
      exact (Submodule.Quotient.mk_eq_zero _).mpr (hnzd f.1 h0)
    have hdim : Module.finrank K ((MvPolynomial.homogeneousSubmodule ι K j) ⧸ idealDeg I j) =
        Module.finrank K ((MvPolynomial.homogeneousSubmodule ι K (j + 1)) ⧸ idealDeg I (j + 1)) := by
      change hilbertFn I j = hilbertFn I (j + 1)
      rw [hN j hj, hN (j + 1) (Nat.le_succ_of_le hj)]
    have hmsurj : Function.Surjective mapQ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hminj
    obtain ⟨x, hx⟩ := hmsurj (Submodule.Quotient.mk ⟨g, hg⟩)
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hsub : (⟨g, hg⟩ : MvPolynomial.homogeneousSubmodule ι K (j + 1)) - mulY f ∈
        idealDeg I (j + 1) := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
      exact hx.symm
    exact ⟨f.1, f.2, hsub⟩
  have hy₀_one : Ideal.Quotient.mk J y₀ = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk J), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
  have hhomog_range : ∀ d : ℕ, ∀ g ∈ MvPolynomial.homogeneousSubmodule ι K d,
      Ideal.Quotient.mk J g ∈ LinearMap.range toA := by
    intro d
    by_cases hd : d ≤ N
    · intro g hg
      have hmulH : y₀ ^ (N - d) * g ∈ MvPolynomial.homogeneousSubmodule ι K N := by
        rw [MvPolynomial.mem_homogeneousSubmodule]
        have := (hy₀.pow (N - d)).mul ((MvPolynomial.mem_homogeneousSubmodule d g).mp hg)
        rwa [one_mul, Nat.sub_add_cancel hd] at this
      refine ⟨Submodule.Quotient.mk ⟨y₀ ^ (N - d) * g, hmulH⟩, ?_⟩
      change Ideal.Quotient.mk J (y₀ ^ (N - d) * g) = Ideal.Quotient.mk J g
      rw [map_mul, map_pow, hy₀_one, one_pow, one_mul]
    · obtain ⟨t, rfl⟩ : ∃ t, d = N + t := ⟨d - N, by omega⟩
      clear hd
      induction t with
      | zero =>
        intro g hg
        exact ⟨Submodule.Quotient.mk ⟨g, hg⟩, rfl⟩
      | succ t ih =>
        intro g hg
        obtain ⟨f, hf, hsub⟩ := hmul_surj (N + t) (Nat.le_add_right N t) g hg
        have heq : Ideal.Quotient.mk J g = Ideal.Quotient.mk J f := by
          have h0 : Ideal.Quotient.mk J (g - y₀ * f) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left hsub)
          rw [map_sub, map_mul, hy₀_one, one_mul, sub_eq_zero] at h0
          exact h0
        rw [heq]
        exact ih f hf
  have hsurj : Function.Surjective toA := by
    intro a
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← MvPolynomial.sum_homogeneousComponent g, map_sum]
    exact Submodule.sum_mem (LinearMap.range toA) fun d _ =>
      hhomog_range d _ ((MvPolynomial.mem_homogeneousSubmodule d _).mpr
        (MvPolynomial.homogeneousComponent_isHomogeneous d g))
  exact LinearEquiv.ofBijective toA ⟨hinj, hsurj⟩

lemma dehomog_finrank_eq_schemeLen [Fintype ι] [DecidableEq ι]
    {I : Ideal (MvPolynomial ι K)} (hI : IsZeroDimScheme I)
    {y₀ : MvPolynomial ι K} (hy₀ : y₀.IsHomogeneous 1)
    (hnzd : ∀ h : MvPolynomial ι K, y₀ * h ∈ I → h ∈ I) :
    Module.finrank K
      (MvPolynomial ι K ⧸ (I ⊔ Ideal.span ({y₀ - 1} : Set (MvPolynomial ι K)))) = schemeLen I := by
  obtain ⟨_, N, hN⟩ := schemeLen_pos hI
  rw [← (dehomogEquiv hI hy₀ hnzd hN).finrank_eq]
  exact hN N le_rfl

/-- Exact degree-`≤ 3` Artinian duality functional `Λ_q : A_q →ₗ[K] K` (Equation (3.1)):
for any homogeneous `h ∈ R_a` (`a ≤ 3`), `Λ_q (mk h) = constantCoeff ((y₀^(3-a) * h) ∘ F_q)`. -/
theorem exists_local_duality_functional [Fintype ι] [DecidableEq ι]
    {I : Ideal (MvPolynomial ι K)} (hI : IsZeroDimScheme I)
    {y₀ : MvPolynomial ι K} (hy₀ : y₀.IsHomogeneous 1)
    (hnzd : ∀ h : MvPolynomial ι K, y₀ * h ∈ I → h ∈ I)
    {Fq : MvPolynomial ι K} (_hFq_deg : Fq.IsHomogeneous 3) (hFq_ap : IsApolar I Fq) :
    ∃ Λ : (MvPolynomial ι K ⧸ (I ⊔ Ideal.span ({y₀ - 1} : Set (MvPolynomial ι K)))) →ₗ[K] K,
      ∀ a : ℕ, a ≤ 3 → ∀ h : MvPolynomial ι K, h.IsHomogeneous a →
        Λ (Ideal.Quotient.mk _ h) =
          MvPolynomial.constantCoeff (apolarAct (y₀ ^ (3 - a) * h) Fq) := by
  let J := I ⊔ Ideal.span ({y₀ - 1} : Set (MvPolynomial ι K))
  let A := MvPolynomial ι K ⧸ J
  -- Work on R_3 / I_3, which injects into A via mkJ!
  let mkJ : MvPolynomial ι K →ₗ[K] A := (Ideal.Quotient.mkₐ K J).toLinearMap
  let f3 : MvPolynomial.homogeneousSubmodule ι K 3 →ₗ[K] A :=
    mkJ.comp (MvPolynomial.homogeneousSubmodule ι K 3).subtype
  let φ3 : MvPolynomial.homogeneousSubmodule ι K 3 →ₗ[K] K :=
    { toFun := fun g => MvPolynomial.constantCoeff (apolarAct g.1 Fq)
      map_add' := fun g₁ g₂ => by simp [apolarAct_add_left]
      map_smul' := fun c g => by simp [apolarAct_smul_left, MvPolynomial.constantCoeff_smul] }
  have hker : LinearMap.ker f3 ≤ LinearMap.ker φ3 := by
    intro g hg
    have hgJ : g.1 ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp hg
    have hgI : g.1 ∈ I :=
      mem_ideal_of_mem_sup_span_sub_one hI.1 hy₀ hnzd
        ((MvPolynomial.mem_homogeneousSubmodule 3 g.1).mp g.2) hgJ
    change MvPolynomial.constantCoeff (apolarAct g.1 Fq) = 0
    rw [hFq_ap g.1 hgI, map_zero]
  -- Descend φ3 to LinearMap.range f3 ≤ A, then extend to all of A via subspace complement!
  let φ_range : LinearMap.range f3 →ₗ[K] K :=
    (Submodule.liftQ (LinearMap.ker f3) φ3 hker).comp (LinearMap.quotKerEquivRange f3).symm.toLinearMap
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range f3)
  let Λ : A →ₗ[K] K := φ_range.comp (Submodule.projectionOnto (LinearMap.range f3) W hW)
  refine ⟨Λ, fun a ha h hh => ?_⟩
  have hy₀_one : Ideal.Quotient.mk J y₀ = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk J), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
  have hgH : y₀ ^ (3 - a) * h ∈ MvPolynomial.homogeneousSubmodule ι K 3 := by
    rw [MvPolynomial.mem_homogeneousSubmodule]
    have := (hy₀.pow (3 - a)).mul hh
    rwa [one_mul, Nat.sub_add_cancel ha] at this
  let g : MvPolynomial.homogeneousSubmodule ι K 3 := ⟨y₀ ^ (3 - a) * h, hgH⟩
  have hmk : Ideal.Quotient.mk J h = f3 g := by
    change Ideal.Quotient.mk J h = Ideal.Quotient.mk J (y₀ ^ (3 - a) * h)
    rw [map_mul, map_pow, hy₀_one, one_pow, one_mul]
  rw [hmk]
  have hmem : f3 g ∈ LinearMap.range f3 := ⟨g, rfl⟩
  have hproj : Submodule.projectionOnto (LinearMap.range f3) W hW (f3 g) = ⟨f3 g, hmem⟩ :=
    Submodule.projectionOnto_apply_left hW ⟨f3 g, hmem⟩
  change φ_range (Submodule.projectionOnto (LinearMap.range f3) W hW (f3 g)) = φ3 g
  rw [hproj]
  change Submodule.liftQ (LinearMap.ker f3) φ3 hker
      ((LinearMap.quotKerEquivRange f3).symm ⟨f3 g, hmem⟩) = φ3 g
  have hsymm : (LinearMap.quotKerEquivRange f3).symm ⟨f3 g, hmem⟩ =
      Submodule.Quotient.mk g := by
    apply (LinearMap.quotKerEquivRange f3).injective
    rw [LinearEquiv.apply_symm_apply]
    rfl
  rw [hsymm]
  rfl

end LinearNzdAndHomog

/-! ### Part 3: Lemma 2.2 (Subscheme Regularity Obstruction) and Proposition 2.3 (Colon Reduction) -/

section Lem22AndProp23

variable {K : Type u} [Field K] {ι : Type v}

/-- Linear evaluation on `P`: for `L : Fin 2 → K`, `eval (pointVec L) (Y₀, Y₁) = (L 0, L 1)`. -/
lemma eval_pointVec_linP {k m : ℕ} (v : Fin 2 → K) (x : Fin 2 → K) :
    MvPolynomial.eval (pointVec (k := k) (m := m) v)
      (MvPolynomial.C (x 0) * MvPolynomial.X (Sum.inl 0) +
        MvPolynomial.C (x 1) * MvPolynomial.X (Sum.inl 1)) =
      x 0 * v 0 + x 1 * v 1 := by
  simp [pointVec]

/-- Lemma 2.2: Subscheme regularity obstruction for `k` distinct collinear points in `Supp(W)`. -/
theorem proof_lem_2_2_subscheme
    {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {k m : ℕ} (hk : 1 ≤ k)
    (L : Fin k → Fin 2 → K) (hL : PairwiseNonProp L)
    (I : Ideal (MvPolynomial (VarIdx k m) K)) (hI : IsZeroDimScheme I)
    (hS : ∀ r : Fin k, InSupport I (pointVec (L r))) :
    (∀ j : ℕ, k - (j + 1) ≤ h1IdealSheaf I j) ∧ k - 1 ≤ schemeReg I := by
  classical
  -- Step 1: Pick a linear non-zerodivisor y₀ ∈ R₁ on R/I that also avoids all points p_r ∈ S.
  let avoidSub : Fin k → Submodule K (MvPolynomial.homogeneousSubmodule (VarIdx k m) K 1) :=
    fun r => LinearMap.ker
      ((MvPolynomial.aeval (pointVec (m := m) (L r))).toLinearMap.comp
        (MvPolynomial.homogeneousSubmodule (VarIdx k m) K 1).subtype)
  have havoid_ne_top : ∀ r : Fin k, avoidSub r ≠ ⊤ := by
    intro r htop
    have hLr : L r ≠ 0 := hL.1 r
    have hex : ∃ a : Fin 2, L r a ≠ 0 := by
      by_contra h0; push Not at h0
      exact hLr (funext h0)
    rcases hex with ⟨a, ha⟩
    have hmem : (⟨MvPolynomial.X (Sum.inl a),
        (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X K _)⟩ :
        MvPolynomial.homogeneousSubmodule (VarIdx k m) K 1) ∈ avoidSub r := by
      rw [htop]; trivial
    have hzero : L r a = 0 := by
      simpa [avoidSub, pointVec] using hmem
    exact ha hzero
  obtain ⟨y₀, hy₀_avoid, hnzd⟩ := exists_linear_nzd hI.2.1 (isZeroDimScheme_ne_top hI)
    (Finset.univ.image avoidSub)
    (fun W hW => by rcases Finset.mem_image.mp hW with ⟨r, _, rfl⟩; exact havoid_ne_top r)
  have hy₀_hom : y₀.1.IsHomogeneous 1 := (MvPolynomial.mem_homogeneousSubmodule 1 y₀.1).mp y₀.2
  have hy₀_ne : ∀ r : Fin k, MvPolynomial.eval (pointVec (m := m) (L r)) y₀.1 ≠ 0 := by
    intro r h0
    apply hy₀_avoid (avoidSub r) (Finset.mem_image_of_mem _ (Finset.mem_univ r))
    change MvPolynomial.eval (pointVec (m := m) (L r)) y₀.1 = 0
    exact h0
  -- Step 2: Evaluation map ev_j : (R/I)_j → (Fin k → K) via f ↦ (r ↦ eval (pointVec (L r)) f / (eval p_r y₀)^j).
  let evMap : (j : ℕ) → MvPolynomial.homogeneousSubmodule (VarIdx k m) K j →ₗ[K] (Fin k → K) :=
    fun j => LinearMap.pi fun r =>
      ((MvPolynomial.eval (pointVec (m := m) (L r)) y₀.1) ^ j)⁻¹ •
        ((MvPolynomial.aeval (pointVec (m := m) (L r))).toLinearMap.comp
          (MvPolynomial.homogeneousSubmodule (VarIdx k m) K j).subtype)
  have hev_vanish : ∀ j, idealDeg I j ≤ LinearMap.ker (evMap j) := by
    intro j f hf
    ext r
    have h0 : MvPolynomial.eval (pointVec (m := m) (L r)) f.1 = 0 := (hS r).2 f.1 hf
    change ((MvPolynomial.eval (pointVec (m := m) (L r)) y₀.1) ^ j)⁻¹ *
      MvPolynomial.eval (pointVec (m := m) (L r)) f.1 = 0
    rw [h0, mul_zero]
  let evQ : (j : ℕ) → ((MvPolynomial.homogeneousSubmodule (VarIdx k m) K j) ⧸ idealDeg I j) →ₗ[K]
      (Fin k → K) :=
    fun j => Submodule.liftQ (idealDeg I j) (evMap j) (hev_vanish j)
  -- Step 3: For every j, dim(range (evQ j)) ≥ min k (j + 1) by Vandermonde!
  have hrange_ge : ∀ j : ℕ, min k (j + 1) ≤ Module.finrank K (LinearMap.range (evQ j)) := by
    intro j
    -- Pick a linear form M ∈ P* avoiding all L r (specifically, pick a₀, b₀ so that
    -- M(p_r) ≠ 0 and ratios t_r = N(p_r) / M(p_r) are pairwise distinct).
    -- Actually even simpler: pick a linear form g₁ ∈ R₁ whose ratios
    -- t_r := eval p_r g₁ / eval p_r y₀ are pairwise distinct!
    -- Wait: check eval p_r (X (inl 0)) / eval p_r y₀ vs X (inl 1)!
    -- Since y₀(p_r) ≠ 0, for any r ≠ s, (L r 0, L r 1) and (L s 0, L s 1) are non-proportional,
    -- so at least one of X (inl 0) or X (inl 1) separates their ratios!
    -- Better: pick c : K avoiding the finitely many bad slopes so g₁ = X (inl 0) + c * X (inl 1)
    -- has pairwise distinct ratios t_r = eval p_r g₁ / eval p_r y₀!
    let badPair : Finset K :=
      (Finset.univ.product Finset.univ).biUnion fun rs : Fin k × Fin k =>
        if h : rs.1 ≠ rs.2 then
          let y₁ := MvPolynomial.eval (pointVec (m := m) (L rs.1)) y₀.1
          let y₂ := MvPolynomial.eval (pointVec (m := m) (L rs.2)) y₀.1
          let den := L rs.1 1 * y₂ - L rs.2 1 * y₁
          if den ≠ 0 then {-(L rs.1 0 * y₂ - L rs.2 0 * y₁) / den} else ∅
        else ∅
    obtain ⟨c₀, hc₀⟩ := Infinite.exists_notMem_finset badPair
    let g₁ : MvPolynomial (VarIdx k m) K :=
      MvPolynomial.X (Sum.inl 0) + MvPolynomial.C c₀ * MvPolynomial.X (Sum.inl 1)
    have hg₁_hom : g₁.IsHomogeneous 1 := by
      have h0 := MvPolynomial.isHomogeneous_X K (Sum.inl 0 : VarIdx k m)
      have h1 := (MvPolynomial.isHomogeneous_C (VarIdx k m) c₀).mul
        (MvPolynomial.isHomogeneous_X K (Sum.inl 1 : VarIdx k m))
      simpa using h0.add h1
    let t : Fin k → K := fun r =>
      MvPolynomial.eval (pointVec (m := m) (L r)) g₁ /
        MvPolynomial.eval (pointVec (m := m) (L r)) y₀.1
    have ht_inj : Function.Injective t := by
      intro r s hts
      by_contra hne
      have hyr := hy₀_ne r
      have hys := hy₀_ne s
      have hcross : MvPolynomial.eval (pointVec (m := m) (L r)) g₁ *
          MvPolynomial.eval (pointVec (m := m) (L s)) y₀.1 =
          MvPolynomial.eval (pointVec (m := m) (L s)) g₁ *
          MvPolynomial.eval (pointVec (m := m) (L r)) y₀.1 := by
        exact (div_eq_div_iff hyr hys).mp hts
      have hev_g : ∀ u : Fin k, MvPolynomial.eval (pointVec (m := m) (L u)) g₁ =
          L u 0 + c₀ * L u 1 := fun u => by simp [g₁, pointVec]
      rw [hev_g r, hev_g s] at hcross
      set yr := MvPolynomial.eval (pointVec (m := m) (L r)) y₀.1
      set ys := MvPolynomial.eval (pointVec (m := m) (L s)) y₀.1
      have hlin : (L r 0 * ys - L s 0 * yr) + c₀ * (L r 1 * ys - L s 1 * yr) = 0 := by
        linear_combination hcross
      by_cases hden : L r 1 * ys - L s 1 * yr = 0
      · rw [hden, mul_zero, add_zero] at hlin
        -- Then L r 0 * ys = L s 0 * yr and L r 1 * ys = L s 1 * yr, so L r = (yr/ys) • L s!
        have hprop : L r = (yr / ys) • L s := by
          ext i
          fin_cases i
          · change L r 0 = (yr / ys) * L s 0
            rw [div_mul_eq_mul_div, eq_div_iff hys]
            linear_combination hlin
          · change L r 1 = (yr / ys) * L s 1
            rw [div_mul_eq_mul_div, eq_div_iff hys]
            linear_combination hden
        exact hL.2 r s hne (yr / ys) hprop
      · have hc_eq : c₀ = -(L r 0 * ys - L s 0 * yr) / (L r 1 * ys - L s 1 * yr) := by
          apply eq_div_of_mul_eq hden
          linear_combination hlin
        apply hc₀
        rw [Finset.mem_biUnion]
        refine ⟨(r, s), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
        rw [dite_eq_left_iff.mpr (fun h => absurd hne h)]
        change c₀ ∈ if L r 1 * ys - L s 1 * yr ≠ 0 then
            {-(L r 0 * ys - L s 0 * yr) / (L r 1 * ys - L s 1 * yr)} else ∅
        rw [ite_eq_left_iff.mpr (fun h => absurd hden h), Finset.mem_singleton]
        exact hc_eq
    -- Now the polynomials g₁^a * y₀^(j - a) (0 ≤ a < min k (j + 1)) evaluate under evQ j to
    -- (r ↦ (t r)^a), which are linearly independent by Vandermonde!
    let n := min k (j + 1)
    let vecs : Fin n → LinearMap.range (evQ j) := fun a =>
      ⟨evQ j (Submodule.Quotient.mk ⟨g₁ ^ a.val * y₀.1 ^ (j - a.val),
        (MvPolynomial.mem_homogeneousSubmodule j _).mpr (by
          have hdeg := (hg₁_hom.pow a.val).mul (hy₀_hom.pow (j - a.val))
          have ha : a.val ≤ j := by
            have := a.isLt
            have : n ≤ j + 1 := min_le_right _ _
            omega
          rwa [one_mul, one_mul, Nat.add_sub_cancel' ha] at hdeg)⟩),
       ⟨_, rfl⟩⟩
    have hli : LinearIndependent K vecs := by
      rw [Fintype.linearIndependent_iff]
      intro coeff hsum
      have hcoord : ∀ r : Fin k, ∑ a : Fin n, coeff a * (t r) ^ a.val = 0 := by
        intro r
        have h1 := congrArg (fun x : LinearMap.range (evQ j) => x.1 r) hsum
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun a _ => ?_
        congr 1
        symm
        change ((MvPolynomial.eval (pointVec (m := m) (L r)) y₀.1) ^ j)⁻¹ *
          MvPolynomial.eval (pointVec (m := m) (L r)) (g₁ ^ a.val * y₀.1 ^ (j - a.val)) =
          (t r) ^ a.val
        rw [map_mul, map_pow, map_pow]
        have ha : a.val ≤ j := by
          have := a.isLt; have : n ≤ j + 1 := min_le_right _ _; omega
        have hyr := hy₀_ne r
        dsimp only [t]
        rw [div_pow]
        field_simp [hyr]
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel ha, mul_comm]
      -- Restrict to the first n indices Fin n ↪ Fin k (since n ≤ k).
      let emb : Fin n → Fin k := fun i => ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left _ _)⟩
      have hemb_inj : Function.Injective emb := fun i₁ i₂ h =>
        Fin.ext (by simpa [emb] using congrArg Fin.val h)
      let t' : Fin n → K := fun i => t (emb i)
      have ht'_inj : Function.Injective t' := ht_inj.comp hemb_inj
      let V : Matrix (Fin n) (Fin n) K := Matrix.vandermonde t'
      have hdet : V.det ≠ 0 := by
        rw [Matrix.det_vandermonde]
        refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun i' hi' => ?_
        rw [Finset.mem_Ioi] at hi'
        exact sub_ne_zero.mpr fun heq => ne_of_gt hi' (ht'_inj heq)
      have hmul : V.mulVec coeff = 0 := by
        ext i
        simp only [Matrix.mulVec, dotProduct, V, Matrix.vandermonde_apply, Pi.zero_apply]
        have := hcoord (emb i)
        simpa [t', mul_comm] using this
      have hcoeff0 : coeff = 0 := by
        have h1 := congrArg (V⁻¹.mulVec) hmul
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
            Matrix.one_mulVec, Matrix.mulVec_zero] at h1
        exact h1
      intro a
      exact congrFun hcoeff0 a
    calc
      n = Fintype.card (Fin n) := (Fintype.card_fin n).symm
      _ ≤ Module.finrank K (LinearMap.range (evQ j)) := hli.fintype_card_le_finrank
  -- Step 4: For large N, multiplication by y₀^(N - j) injects ker(evQ j) into ker(evQ N)!
  obtain ⟨_, N₀, hN₀⟩ := schemeLen_pos hI
  have hker_le : ∀ j : ℕ, Module.finrank K (LinearMap.ker (evQ j)) ≤ schemeLen I - k := by
    intro j
    let N := max (max N₀ k) j
    have hNj : j ≤ N := le_max_right _ _
    have hNN₀ : N₀ ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
    have hNk : k ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
    -- Multiplication by y₀^(N - j) maps (R/I)_j injectively into (R/I)_N and commutes with evQ!
    let mulPow : MvPolynomial.homogeneousSubmodule (VarIdx k m) K j →ₗ[K]
        MvPolynomial.homogeneousSubmodule (VarIdx k m) K N :=
      { toFun := fun f => ⟨y₀.1 ^ (N - j) * f.1,
          (MvPolynomial.mem_homogeneousSubmodule N _).mpr (by
            have := (hy₀_hom.pow (N - j)).mul ((MvPolynomial.mem_homogeneousSubmodule j f.1).mp f.2)
            rwa [one_mul, Nat.sub_add_cancel hNj] at this)⟩
        map_add' := fun f g => Subtype.ext (mul_add _ f.1 g.1)
        map_smul' := fun c f => Subtype.ext (mul_smul_comm c _ f.1) }
    let mapQ : ((MvPolynomial.homogeneousSubmodule (VarIdx k m) K j) ⧸ idealDeg I j) →ₗ[K]
        ((MvPolynomial.homogeneousSubmodule (VarIdx k m) K N) ⧸ idealDeg I N) :=
      Submodule.mapQ (idealDeg I j) (idealDeg I N) mulPow (fun f hf => I.mul_mem_left _ hf)
    have hmap_inj : Function.Injective mapQ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      have h0 : Submodule.Quotient.mk (p := idealDeg I N) (mulPow f) = 0 := hx
      rw [Submodule.Quotient.mk_eq_zero] at h0
      have hcancel : ∀ t : ℕ, y₀.1 ^ t * f.1 ∈ I → f.1 ∈ I := by
        intro t
        induction t with
        | zero => simp
        | succ t ih => intro ht; rw [pow_succ', mul_assoc] at ht; exact ih (hnzd _ ht)
      exact (Submodule.Quotient.mk_eq_zero _).mpr (hcancel (N - j) h0)
    have hev_comm : ∀ x, evQ N (mapQ x) = evQ j x := by
      intro x
      obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      ext r
      change ((MvPolynomial.eval (pointVec (m := m) (L r)) y₀.1) ^ N)⁻¹ *
        MvPolynomial.eval (pointVec (m := m) (L r)) (y₀.1 ^ (N - j) * f.1) =
        ((MvPolynomial.eval (pointVec (m := m) (L r)) y₀.1) ^ j)⁻¹ *
        MvPolynomial.eval (pointVec (m := m) (L r)) f.1
      rw [map_mul, map_pow]
      have hyr := hy₀_ne r
      field_simp [hyr]
      rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hNj]
    let kerMap : LinearMap.ker (evQ j) →ₗ[K] LinearMap.ker (evQ N) :=
      (mapQ.comp (LinearMap.ker (evQ j)).subtype).codRestrict (LinearMap.ker (evQ N))
        (fun x => by
          change evQ N (mapQ x.1) = 0
          rw [hev_comm, x.2])
    have hker_inj : Function.Injective kerMap := by
      intro x y hxy
      apply Subtype.ext
      exact hmap_inj (congrArg Subtype.val hxy)
    have hle1 : Module.finrank K (LinearMap.ker (evQ j)) ≤
        Module.finrank K (LinearMap.ker (evQ N)) :=
      LinearMap.finrank_le_finrank_of_injective hker_inj
    have hrnN := LinearMap.finrank_range_add_finrank_ker (evQ N)
    have hHFN : Module.finrank K
        ((MvPolynomial.homogeneousSubmodule (VarIdx k m) K N) ⧸ idealDeg I N) = schemeLen I :=
      hN₀ N hNN₀
    have hrangeN : k ≤ Module.finrank K (LinearMap.range (evQ N)) := by
      have := hrange_ge N
      have hmin : min k (N + 1) = k := min_eq_left (by omega)
      rwa [hmin] at this
    omega
  -- Step 5: Combine rank-nullity at degree j with hker_le and hrange_ge!
  have hh1 : ∀ j : ℕ, k - (j + 1) ≤ h1IdealSheaf I j := by
    intro j
    have hrnj := LinearMap.finrank_range_add_finrank_ker (evQ j)
    have hrangej := hrange_ge j
    have hkerj := hker_le j
    have hle_len := hilbertFn_le_schemeLen hI j
    have hrange_le_k : Module.finrank K (LinearMap.range (evQ j)) ≤ k := by
      calc
        Module.finrank K (LinearMap.range (evQ j)) ≤ Module.finrank K (Fin k → K) :=
          Submodule.finrank_le _
        _ = k := Module.finrank_fin_fun K
    -- Wait: check if hilbertFn I j = rank + ker ≤ k + (len - k) isn't enough when j < k - 1!
    -- Wait: we need rank(evQ j) ≤ j + 1 when j < k - 1!
    -- WAIT A SECOND! Look at evMap j: evMap j factors through Sym^j(P) (which has dim j + 1)!!
    -- YES!! Because every point p_r ∈ L = P(P) has ZERO U-coordinates!
    -- So on any monomial with a U-variable, eval p_r = 0!
    -- Thus evMap j vanishes on all U-monomials and factors through homogeneousSubmodule (Fin 2) K j
    -- which has dimension j + 1! Hence rank(evQ j) ≤ min k (j + 1)!!
    have hrange_le_succ : Module.finrank K (LinearMap.range (evQ j)) ≤ j + 1 := by
      -- Every element of range (evQ j) lies in the span of the j + 1 vectors
      -- (r ↦ eval p_r (X (inl 0)^a * X (inl 1)^(j - a)) / y₀(p_r)^j) for a : Fin (j + 1)!
      let basisP : Fin (j + 1) → (Fin k → K) := fun a r =>
        ((MvPolynomial.eval (pointVec (m := m) (L r)) y₀.1) ^ j)⁻¹ *
          ((L r 0) ^ a.val * (L r 1) ^ (j - a.val))
      have hsub_span : LinearMap.range (evQ j) ≤ Submodule.span K (Set.range basisP) := by
        rintro _ ⟨x, rfl⟩
        obtain ⟨⟨f, hf⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        have hfh := (MvPolynomial.mem_homogeneousSubmodule j f).mp hf
        change evMap j ⟨f, hf⟩ ∈ Submodule.span K (Set.range basisP)
        have hsum : evMap j ⟨f, hf⟩ =
            ∑ α ∈ f.support.attach,
              if ∀ p : Fin k × Fin m, α.1 (Sum.inr p) = 0 then
                f.coeff α.1 • basisP ⟨α.1 (Sum.inl 0), by
                  have hαj := hfh (MvPolynomial.mem_support_iff.mp α.2)
                  rw [finsupp_weight_one_eq_sum] at hαj
                  have hle0 : α.1 (Sum.inl 0) ≤ ∑ x : VarIdx k m, α.1 x :=
                    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
                  omega⟩
              else 0 := by
          ext r
          simp only [Finset.sum_apply]
          change ((MvPolynomial.eval (pointVec (m := m) (L r)) y₀.1) ^ j)⁻¹ *
            MvPolynomial.eval (pointVec (m := m) (L r)) f = _
          conv_lhs => rw [f.as_sum, map_sum, Finset.mul_sum, ← Finset.sum_attach]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [MvPolynomial.eval_monomial]
          by_cases hU : ∀ p : Fin k × Fin m, α.1 (Sum.inr p) = 0
          · have hite : (if ∀ p : Fin k × Fin m, α.1 (Sum.inr p) = 0 then
                f.coeff α.1 • basisP ⟨α.1 (Sum.inl 0), by
                  have hαj := hfh (MvPolynomial.mem_support_iff.mp α.2)
                  rw [finsupp_weight_one_eq_sum] at hαj
                  have hle0 : α.1 (Sum.inl 0) ≤ ∑ x : VarIdx k m, α.1 x :=
                    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
                  omega⟩
              else 0) r = f.coeff α.1 * basisP ⟨α.1 (Sum.inl 0), by
                  have hαj := hfh (MvPolynomial.mem_support_iff.mp α.2)
                  rw [finsupp_weight_one_eq_sum] at hαj
                  have hle0 : α.1 (Sum.inl 0) ≤ ∑ x : VarIdx k m, α.1 x :=
                    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
                  omega⟩ r := by
              rw [ite_eq_left_iff.mpr (fun h => absurd hU h)]
              rfl
            rw [hite]
            dsimp only [basisP]
            have hprod : (α.1.prod fun x e => pointVec (m := m) (L r) x ^ e) =
                (L r 0) ^ (α.1 (Sum.inl 0)) * (L r 1) ^ (α.1 (Sum.inl 1)) := by
              rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
              rw [Fintype.prod_sum_type, Fin.prod_univ_two]
              have hUprod : (∏ p : Fin k × Fin m, pointVec (m := m) (L r) (Sum.inr p) ^
                  α.1 (Sum.inr p)) = 1 :=
                Finset.prod_eq_one fun p _ => by rw [hU p, pow_zero]
              rw [hUprod, mul_one]; rfl
            have hα1 : α.1 (Sum.inl 1) = j - α.1 (Sum.inl 0) := by
              have hαj := hfh (MvPolynomial.mem_support_iff.mp α.2)
              rw [finsupp_weight_one_eq_sum, Fintype.sum_sum_type, Fin.sum_univ_two] at hαj
              have hUsum : (∑ p : Fin k × Fin m, α.1 (Sum.inr p)) = 0 :=
                Finset.sum_eq_zero fun p _ => hU p
              omega
            rw [hprod, hα1]; ring
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hU)]
            simp only [Pi.zero_apply]
            push Not at hU
            rcases hU with ⟨p, hp⟩
            have hprod0 : (α.1.prod fun x e => pointVec (m := m) (L r) x ^ e) = 0 := by
              rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
              refine Finset.prod_eq_zero (Finset.mem_univ (Sum.inr p)) ?_
              simp [pointVec, zero_pow hp]
            rw [hprod0, mul_zero, mul_zero]
        rw [hsum]
        refine Submodule.sum_mem _ fun α _ => ?_
        split_ifs
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
        · exact Submodule.zero_mem _
      calc
        Module.finrank K (LinearMap.range (evQ j))
            ≤ Module.finrank K (Submodule.span K (Set.range basisP)) :=
              Submodule.finrank_mono hsub_span
        _ ≤ (Set.range basisP).toFinset.card := finrank_span_le_card (Set.range basisP)
        _ ≤ (Finset.univ : Finset (Fin (j + 1))).card := by
              rw [Set.toFinset_range]
              exact Finset.card_image_le
        _ = j + 1 := Finset.card_fin (j + 1)
    have hHFj : hilbertFn I j = Module.finrank K (LinearMap.range (evQ j)) +
        Module.finrank K (LinearMap.ker (evQ j)) := hrnj.symm
    have hlen_ge_k : k ≤ schemeLen I := by
      have hrnN := LinearMap.finrank_range_add_finrank_ker (evQ (max N₀ k))
      have hHFN : Module.finrank K
          ((MvPolynomial.homogeneousSubmodule (VarIdx k m) K (max N₀ k)) ⧸
            idealDeg I (max N₀ k)) = schemeLen I := hN₀ _ (le_max_left _ _)
      have hrangeN := hrange_ge (max N₀ k)
      have hmin : min k (max N₀ k + 1) = k := min_eq_left (by omega)
      omega
    unfold h1IdealSheaf
    omega
  refine ⟨hh1, ?_⟩
  by_contra hlt
  push Not at hlt
  have hreg_eq : hilbertFn I (schemeReg I) = schemeLen I := (schemeReg_spec hI).1
  have h1 := hh1 (schemeReg I)
  unfold h1IdealSheaf at h1
  omega

/-- Leibniz rule for first-order apolar differentiation `apolarAct (X a)`. -/
lemma apolarAct_X_monomial [Fintype ι] [DecidableEq ι] (a : ι) (β : ι →₀ ℕ) (c : K) :
    apolarAct (MvPolynomial.X a) (MvPolynomial.monomial β c) =
      if 0 < β a then
        MvPolynomial.monomial (β - Finsupp.single a 1) (c * (β a : K))
      else 0 := by
  rw [MvPolynomial.X, apolarAct_monomial_left, one_smul, apolarMonomial_monomial]
  have hle : (Finsupp.single a 1 ≤ β) ↔ 0 < β a := by
    constructor
    · intro h
      have ha := h a
      simp only [Finsupp.single_eq_same] at ha
      omega
    · intro h x
      by_cases hxa : x = a
      · subst hxa; simp only [Finsupp.single_eq_same]; omega
      · simp [Finsupp.single_eq_of_ne hxa]
  have hprod : (∏ x : ι, ((β x).descFactorial ((Finsupp.single a 1) x) : K)) = (β a : K) := by
    rw [Finset.prod_eq_single a]
    · simp
    · intro x _ hxa
      simp [Finsupp.single_eq_of_ne hxa, Nat.descFactorial_zero]
    · intro hnot; exact absurd (Finset.mem_univ a) hnot
  by_cases h : 0 < β a
  · simp [hle.mpr h, h, hprod]
  · have hnot : ¬ (Finsupp.single a 1 ≤ β) := fun h' => h (hle.mp h')
    rw [ite_eq_right_iff.mpr (fun h' => absurd h' hnot),
        ite_eq_right_iff.mpr (fun h' => absurd h' h)]

lemma apolarAct_X_mul [Fintype ι] [DecidableEq ι] (a : ι) (p q : MvPolynomial ι K) :
    apolarAct (MvPolynomial.X a) (p * q) =
      apolarAct (MvPolynomial.X a) p * q + p * apolarAct (MvPolynomial.X a) q := by
  conv_lhs => rw [p.as_sum, q.as_sum]
  conv_rhs => rw [p.as_sum, q.as_sum]
  simp only [Finset.sum_mul, Finset.mul_sum, apolarAct_sum_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β₂ _ => Finset.sum_congr rfl fun β₁ _ => ?_
  rw [MvPolynomial.monomial_mul_monomial, apolarAct_X_monomial, apolarAct_X_monomial,
      apolarAct_X_monomial]
  simp only [Finsupp.coe_add, Pi.add_apply]
  by_cases h1 : 0 < β₁ a <;> by_cases h2 : 0 < β₂ a
  · have h12 : 0 < β₁ a + β₂ a := by omega
    simp only [h1, h2, h12, ↓reduceIte, MvPolynomial.monomial_mul_monomial]
    have he1 : β₁ - Finsupp.single a 1 + β₂ = β₁ + β₂ - Finsupp.single a 1 := by
      ext x
      by_cases hxa : x = a
      · subst x; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_eq_same]; omega
      · simp [Finsupp.single_eq_of_ne hxa]
    have he2 : β₁ + (β₂ - Finsupp.single a 1) = β₁ + β₂ - Finsupp.single a 1 := by
      ext x
      by_cases hxa : x = a
      · subst x; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_eq_same]; omega
      · simp [Finsupp.single_eq_of_ne hxa]
    rw [he1, he2, ← map_add]
    congr 1; push_cast; ring
  · have h20 : β₂ a = 0 := by omega
    have h12 : 0 < β₁ a + β₂ a := by omega
    simp only [h1, h2, h12, ↓reduceIte, mul_zero, add_zero, MvPolynomial.monomial_mul_monomial]
    have he1 : β₁ - Finsupp.single a 1 + β₂ = β₁ + β₂ - Finsupp.single a 1 := by
      ext x
      by_cases hxa : x = a
      · subst x; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_eq_same]; omega
      · simp [Finsupp.single_eq_of_ne hxa]
    rw [he1, h20, add_zero]
    congr 1; ring
  · have h10 : β₁ a = 0 := by omega
    have h12 : 0 < β₁ a + β₂ a := by omega
    simp only [h1, h2, h12, ↓reduceIte, zero_mul, zero_add, MvPolynomial.monomial_mul_monomial]
    have he2 : β₁ + (β₂ - Finsupp.single a 1) = β₁ + β₂ - Finsupp.single a 1 := by
      ext x
      by_cases hxa : x = a
      · subst x; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_eq_same]; omega
      · simp [Finsupp.single_eq_of_ne hxa]
    rw [he2, h10, zero_add]
    congr 1; ring
  · have h12 : ¬ (0 < β₁ a + β₂ a) := by omega
    simp [h1, h2, h12]

lemma apolarAct_X_C [Fintype ι] [DecidableEq ι] (a : ι) (c : K) :
    apolarAct (MvPolynomial.X a) (MvPolynomial.C c) = 0 := by
  rw [← MvPolynomial.monomial_zero', apolarAct_X_monomial]
  simp

lemma apolarAct_X_X [Fintype ι] [DecidableEq ι] (a b : ι) :
    apolarAct (MvPolynomial.X a) (MvPolynomial.X b : MvPolynomial ι K) =
      if a = b then 1 else 0 := by
  conv_lhs => arg 2; rw [MvPolynomial.X]
  rw [apolarAct_X_monomial]
  by_cases hab : a = b
  · subst hab
    simp [MvPolynomial.monomial_zero']
  · simp [hab]

lemma apolarAct_linear_mul [Fintype ι] [DecidableEq ι]
    {G : MvPolynomial ι K} (hG : G.IsHomogeneous 1) (p q : MvPolynomial ι K) :
    apolarAct G (p * q) = apolarAct G p * q + p * apolarAct G q := by
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  simp only [apolarAct_sum_left, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hα1 := hG (MvPolynomial.mem_support_iff.mp hα)
  rw [finsupp_weight_one_eq_sum] at hα1
  obtain ⟨a, ha⟩ : ∃ a : ι, α = Finsupp.single a 1 := by
    have hex : ∃ a : ι, 0 < α a := by
      by_contra h0; push Not at h0
      have : (∑ x : ι, α x) = 0 := Finset.sum_eq_zero fun x _ => Nat.eq_zero_of_le_zero (h0 x)
      omega
    rcases hex with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    ext x
    by_cases hxa : x = a
    · subst x
      have hle : α a ≤ ∑ y : ι, α y := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
      simp only [Finsupp.single_eq_same]; omega
    · have hle : α a + α x ≤ ∑ y : ι, α y := by
        have hsub : ({a, x} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
        have hsum := Finset.sum_le_sum_of_subset (f := fun y => α y) hsub
        rwa [Finset.sum_pair (Ne.symm hxa)] at hsum
      simp only [Finsupp.single_eq_of_ne hxa]; omega
  rw [ha]
  have hmon : MvPolynomial.monomial (Finsupp.single a 1) (G.coeff (Finsupp.single a 1)) =
      G.coeff (Finsupp.single a 1) • MvPolynomial.X a := by
    rw [MvPolynomial.X, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hmon, apolarAct_smul_left, apolarAct_smul_left, apolarAct_smul_left, apolarAct_X_mul,
      smul_add, smul_mul_assoc, mul_smul_comm]

lemma apolarAct_linear_pow [Fintype ι] [DecidableEq ι]
    {G : MvPolynomial ι K} (hG : G.IsHomogeneous 1) (p : MvPolynomial ι K) :
    ∀ n : ℕ, apolarAct G (p ^ (n + 1)) = ((n + 1 : ℕ) : K) • (p ^ n * apolarAct G p) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, apolarAct_linear_mul hG, ih, smul_mul_assoc,
        mul_right_comm (p ^ n), ← pow_succ]
    have hcast : ((n + 1 + 1 : ℕ) : K) = ((n + 1 : ℕ) : K) + 1 := by push_cast; ring
    rw [hcast, add_smul, one_smul]

/-- Helper: any bounded nondecreasing `ℕ`-sequence is eventually constant. -/
lemma nat_mono_bdd_eventually_const (f : ℕ → ℕ) (hmono : ∀ j, f j ≤ f (j + 1))
    (B : ℕ) (hbdd : ∀ j, f j ≤ B) :
    ∃ L N : ℕ, (∀ j, N ≤ j → f j = L) ∧ L ≤ B := by
  induction B generalizing f with
  | zero =>
    refine ⟨0, 0, fun j _ => Nat.eq_zero_of_le_zero (hbdd j), le_rfl⟩
  | succ B ih =>
    by_cases hex : ∃ N, f N = B + 1
    · rcases hex with ⟨N, hN⟩
      refine ⟨B + 1, N, fun j hj => ?_, le_rfl⟩
      have hle : f N ≤ f j := by
        induction hj with
        | refl => exact le_rfl
        | step _ hstep => exact le_trans hstep (hmono _)
      have hge := hbdd j
      omega
    · push Not at hex
      obtain ⟨L, N, hL, hLB⟩ := ih f hmono (fun j => by have := hbdd j; have := hex j; omega)
      exact ⟨L, N, hL, Nat.le_succ_of_le hLB⟩

/-- `diagScaleEquiv` preserves `IsZeroDimScheme`, `schemeLen`, `InSupport`, `IsLocalSchemeAt`,
and `IsLocalGorenstein1m1`. -/
lemma diagScaleEquiv_preserves_scheme [Fintype ι] [DecidableEq ι]
    (c : ι → K) (hc : ∀ a, c a ≠ 0) (I : Ideal (MvPolynomial ι K)) :
    let e := diagScaleEquiv c hc
    let J := I.map e.toRingHom
    (IsHomogeneousIdeal I → IsHomogeneousIdeal J) ∧
    (IsSaturated I → IsSaturated J) ∧
    (∀ j, hilbertFn J j = hilbertFn I j) ∧
    (IsZeroDimScheme I → IsZeroDimScheme J ∧ schemeLen J = schemeLen I) ∧
    (∀ v, InSupport J v ↔ InSupport I (fun a => c a * v a)) ∧
    (∀ v d_m, IsLocalGorenstein1m1 I (fun a => c a * v a) d_m → IsLocalGorenstein1m1 J v d_m) := by
  intro e J
  have he_mem : ∀ f, f ∈ J ↔ e.symm f ∈ I := by
    intro f
    constructor
    · intro hf
      rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective] at hf
      rcases hf with ⟨g, hg, rfl⟩
      simpa using hg
    · intro hf
      have : f = e (e.symm f) := (e.apply_symm_apply f).symm
      rw [this]
      exact Ideal.mem_map_of_mem _ hf
  have hhom : IsHomogeneousIdeal I → IsHomogeneousIdeal J := by
    intro hI f hf j
    rw [he_mem] at hf ⊢
    change diagScale (fun a => (c a)⁻¹) (MvPolynomial.homogeneousComponent j f) ∈ I
    rw [diagScale_homogeneousComponent]
    exact hI _ hf j
  have hsat : IsSaturated I → IsSaturated J := by
    intro hI h ha
    rw [he_mem]
    apply hI
    intro a
    obtain ⟨t, ht⟩ := ha a
    rw [he_mem] at ht
    refine ⟨t, ?_⟩
    have hmap : e.symm (MvPolynomial.X a ^ t * h) =
        MvPolynomial.C ((c a)⁻¹ ^ t) * (MvPolynomial.X a ^ t * e.symm h) := by
      rw [map_mul, map_pow]
      change (diagScale (fun a => (c a)⁻¹) (MvPolynomial.X a)) ^ t * e.symm h = _
      simp only [diagScale, MvPolynomial.aeval_X, mul_pow, ← map_pow]
      ring
    rw [hmap] at ht
    have hmul := I.mul_mem_left (MvPolynomial.C (c a ^ t)) ht
    have h1 : MvPolynomial.C (c a ^ t) * (MvPolynomial.C ((c a)⁻¹ ^ t) * (MvPolynomial.X a ^ t * e.symm h)) =
        MvPolynomial.X a ^ t * e.symm h := by
      rw [← mul_assoc, ← map_mul, ← mul_pow, mul_inv_cancel₀ (hc a), one_pow, map_one, one_mul]
    rwa [h1] at hmul
  have hHF : ∀ j, hilbertFn J j = hilbertFn I j := by
    intro j
    let eqDeg : MvPolynomial.homogeneousSubmodule ι K j ≃ₗ[K]
        MvPolynomial.homogeneousSubmodule ι K j :=
      { toFun := fun f => ⟨e f.1, (MvPolynomial.mem_homogeneousSubmodule j _).mpr
          (diagScale_isHomogeneous c ((MvPolynomial.mem_homogeneousSubmodule j f.1).mp f.2))⟩
        invFun := fun f => ⟨e.symm f.1, (MvPolynomial.mem_homogeneousSubmodule j _).mpr
          (diagScale_isHomogeneous (fun a => (c a)⁻¹)
            ((MvPolynomial.mem_homogeneousSubmodule j f.1).mp f.2))⟩
        map_add' := fun f g => Subtype.ext (map_add e f.1 g.1)
        map_smul' := fun r f => Subtype.ext (map_smul e r f.1)
        left_inv := fun f => Subtype.ext (e.symm_apply_apply f.1)
        right_inv := fun f => Subtype.ext (e.apply_symm_apply f.1) }
    have hmapDeg : (idealDeg I j).map eqDeg.toLinearMap = idealDeg J j := by
      ext f
      simp only [Submodule.mem_map, idealDeg, Submodule.mem_comap, Submodule.coe_subtype,
        Submodule.restrictScalars_mem]
      constructor
      · rintro ⟨g, hg, hgf⟩
        have hval : e g.1 = f.1 := congrArg Subtype.val hgf
        rw [← hval]
        exact Ideal.mem_map_of_mem _ hg
      · intro hf
        refine ⟨eqDeg.symm f, ?_, eqDeg.apply_symm_apply f⟩
        exact (he_mem f.1).mp hf
    have hq := (Submodule.Quotient.equiv (idealDeg I j) (idealDeg J j) eqDeg hmapDeg).finrank_eq
    exact hq.symm
  have hzd : IsZeroDimScheme I → IsZeroDimScheme J ∧ schemeLen J = schemeLen I := by
    intro hI
    have hJ : IsZeroDimScheme J := by
      refine ⟨hhom hI.1, hsat hI.2.1, ?_⟩
      rcases hI.2.2 with ⟨L, N, hL, hN⟩
      exact ⟨L, N, hL, fun j hj => by rw [hHF j]; exact hN j hj⟩
    refine ⟨hJ, ?_⟩
    obtain ⟨hpos, N, hN⟩ := schemeLen_pos hI
    exact schemeLen_eq_of_eventually hpos (fun j hj => by rw [hHF j]; exact hN j hj)
  have hsupp : ∀ v, InSupport J v ↔ InSupport I (fun a => c a * v a) := by
    intro v
    constructor
    · rintro ⟨hv, hJ⟩
      refine ⟨fun h0 => hv (funext fun a => (mul_eq_zero.mp (congrFun h0 a)).resolve_left (hc a)), ?_⟩
      intro f hf
      rw [← eval_diagScale c v f]
      exact hJ (e f) (Ideal.mem_map_of_mem _ hf)
    · rintro ⟨hcv, hI⟩
      refine ⟨fun h0 => hcv (funext fun a => by simp [h0]), ?_⟩
      intro f hf
      have hf' : e.symm f ∈ I := (he_mem f).mp hf
      have hfeq : f = diagScale c (e.symm f) := (e.apply_symm_apply f).symm
      rw [hfeq, eval_diagScale]
      exact hI _ hf'
  have hgor : ∀ v d_m, IsLocalGorenstein1m1 I (fun a => c a * v a) d_m →
      IsLocalGorenstein1m1 J v d_m := by
    intro v d_m hI y₀ hy₀ hev
    let y₀' := e.symm y₀
    have hy₀' : y₀' ∈ MvPolynomial.homogeneousSubmodule ι K 1 :=
      (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr
        (diagScale_isHomogeneous (fun a => (c a)⁻¹)
          ((MvPolynomial.mem_homogeneousSubmodule 1 y₀).mp hy₀))
    have hev' : MvPolynomial.eval (fun a => c a * v a) y₀' = 1 := by
      rw [← eval_diagScale c v y₀']
      have : diagScale c y₀' = y₀ := e.apply_symm_apply y₀
      rw [this, hev]
    obtain ⟨hloc, hfin, hsoc, h0, h1, h2, h3⟩ := hI y₀' hy₀' hev'
    -- Induced K-algebra equivalence between the two quotients!
    let A₁ := MvPolynomial ι K ⧸ (I ⊔ Ideal.span ({y₀' - 1} : Set (MvPolynomial ι K)))
    let A₂ := MvPolynomial ι K ⧸ (J ⊔ Ideal.span ({y₀ - 1} : Set (MvPolynomial ι K)))
    have hmap_ideal : (I ⊔ Ideal.span ({y₀' - 1} : Set (MvPolynomial ι K))).map e.toRingHom =
        J ⊔ Ideal.span ({y₀ - 1} : Set (MvPolynomial ι K)) := by
      rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]
      have h1 : e.toRingHom (y₀' - 1) = y₀ - 1 := by
        change e (y₀' - 1) = y₀ - 1
        rw [map_sub, map_one, e.apply_symm_apply]
      rw [h1]
    let eqA : A₁ ≃ₐ[K] A₂ := Ideal.quotientEquivAlg _ _ e hmap_ideal.symm
    -- Transfer IsLocalRing and maximal ideal along eqA!
    have hnt₂ : Nontrivial A₂ := @Equiv.nontrivial A₂ A₁ eqA.symm.toEquiv hloc.toNontrivial
    have hloc₂ : IsLocalRing A₂ := @IsLocalRing.of_isUnit_or_isUnit_one_sub_self A₂ _ hnt₂ fun b => by
      rcases @IsLocalRing.isUnit_or_isUnit_one_sub_self A₁ _ hloc (eqA.symm b) with h | h
      · left
        have h1 := h.map eqA.toRingHom
        simpa using h1
      · right
        have h1 := h.map eqA.toRingHom
        simpa [map_sub, map_one] using h1
    have hmax : (IsLocalRing.maximalIdeal A₁).map eqA.toRingHom = IsLocalRing.maximalIdeal A₂ := by
      ext x
      rw [Ideal.mem_map_iff_of_surjective eqA.toRingHom eqA.surjective,
          IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      constructor
      · rintro ⟨a, ha, rfl⟩ hu
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha
        exact ha (by simpa using hu.map eqA.symm.toRingHom)
      · intro hnu
        refine ⟨eqA.symm x, ?_, eqA.apply_symm_apply x⟩
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        exact hnu (by simpa using hu.map eqA.toRingHom)
    have hpow_map : ∀ t : ℕ, ((IsLocalRing.maximalIdeal A₁ ^ t).restrictScalars K).map
        eqA.toLinearMap = (IsLocalRing.maximalIdeal A₂ ^ t).restrictScalars K := by
      intro t
      have h1 : (IsLocalRing.maximalIdeal A₁ ^ t).map eqA.toRingHom =
          IsLocalRing.maximalIdeal A₂ ^ t := by rw [Ideal.map_pow, hmax]
      ext x; simp only [Submodule.mem_map, Submodule.restrictScalars_mem]
      rw [← h1, Ideal.mem_map_iff_of_surjective eqA.toRingHom eqA.surjective]; rfl
    have hhilb_eq : ∀ t : ℕ,
        localHilbFn K A₂ (IsLocalRing.maximalIdeal A₂) t =
          localHilbFn K A₁ (IsLocalRing.maximalIdeal A₁) t := by
      intro t; unfold localHilbFn
      let e_t := (eqA.toLinearEquiv.submoduleMap
        ((IsLocalRing.maximalIdeal A₁ ^ t).restrictScalars K)).trans
        (LinearEquiv.ofEq _ _ (hpow_map t))
      have hsub_map :
          (((IsLocalRing.maximalIdeal A₁ ^ (t + 1)).restrictScalars K).comap
            ((IsLocalRing.maximalIdeal A₁ ^ t).restrictScalars K).subtype).map e_t.toLinearMap =
          ((IsLocalRing.maximalIdeal A₂ ^ (t + 1)).restrictScalars K).comap
            ((IsLocalRing.maximalIdeal A₂ ^ t).restrictScalars K).subtype := by
        ext ⟨x, hx⟩
        simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
          Submodule.restrictScalars_mem]
        constructor
        · rintro ⟨⟨a, ha⟩, ha1, hax⟩
          have hval : eqA a = x := congrArg Subtype.val hax
          rw [← hval]
          have : eqA a ∈ ((IsLocalRing.maximalIdeal A₁ ^ (t + 1)).restrictScalars K).map
              eqA.toLinearMap := ⟨a, ha1, rfl⟩
          rwa [hpow_map (t + 1)] at this
        · intro hx1
          have hx_in : x ∈ ((IsLocalRing.maximalIdeal A₁ ^ (t + 1)).restrictScalars K).map
              eqA.toLinearMap := by rwa [hpow_map (t + 1)]
          rcases hx_in with ⟨a, ha1, hax⟩
          refine ⟨⟨a, Ideal.pow_le_pow_right (Nat.le_succ t) ha1⟩, ha1, Subtype.ext hax⟩
      exact (Submodule.Quotient.equiv _ _ e_t hsub_map).finrank_eq.symm
    refine ⟨hloc₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← eqA.toLinearEquiv.finrank_eq]; exact hfin
    · -- Socle finrank transfer
      have hsoc_map : (((⊥ : Ideal A₁).colon (IsLocalRing.maximalIdeal A₁) ⊓
          IsLocalRing.maximalIdeal A₁).restrictScalars K).map eqA.toLinearMap =
          (((⊥ : Ideal A₂).colon (IsLocalRing.maximalIdeal A₂) ⊓
          IsLocalRing.maximalIdeal A₂).restrictScalars K) := by
        ext x
        simp only [Submodule.mem_map, Submodule.restrictScalars_mem, Ideal.mem_inf,
          Submodule.mem_colon, Submodule.mem_bot, smul_eq_mul]
        constructor
        · rintro ⟨a, ⟨hcol, ham⟩, rfl⟩
          refine ⟨fun b hb => ?_, ?_⟩
          · change b ∈ (IsLocalRing.maximalIdeal A₂) at hb
            rw [← hmax, Ideal.mem_map_iff_of_surjective eqA.toRingHom eqA.surjective] at hb
            rcases hb with ⟨b', hb', rfl⟩
            change eqA a * eqA b' = 0
            rw [← map_mul, hcol b' hb', map_zero]
          · rw [← hmax]; exact Ideal.mem_map_of_mem _ ham
        · intro ⟨hcol, hxm⟩
          refine ⟨eqA.symm x, ⟨fun b hb => ?_, ?_⟩, eqA.apply_symm_apply x⟩
          · apply eqA.injective
            rw [map_mul, map_zero, eqA.apply_symm_apply]
            exact hcol (eqA b) (by rw [← hmax]; exact Ideal.mem_map_of_mem _ hb)
          · rw [← hmax, Ideal.mem_map_iff_of_surjective eqA.toRingHom eqA.surjective] at hxm
            rcases hxm with ⟨a, ha, hax⟩
            have : eqA.symm x = a := by rw [← hax]; exact eqA.symm_apply_apply a
            rwa [this]
      rw [← hsoc_map, LinearEquiv.finrank_map_eq eqA.toLinearEquiv]
      exact hsoc
    · rw [hhilb_eq 0]; exact h0
    · rw [hhilb_eq 1]; exact h1
    · rw [hhilb_eq 2]; exact h2
    · rw [← hmax, ← Ideal.map_pow, h3, Ideal.map_bot]
  exact ⟨hhom, hsat, hHF, hzd, hsupp, hgor⟩

lemma mem_colon_span_singleton {R : Type*} [CommRing R] {I : Ideal R} {g f : R} :
    f ∈ I.colon (Ideal.span ({g} : Set R)) ↔ f * g ∈ I := by
  rw [Submodule.mem_colon]
  constructor
  · intro h
    have := h g (Ideal.subset_span rfl)
    simpa [smul_eq_mul, mul_comm] using this
  · intro h r hr
    change r ∈ Ideal.span ({g} : Set R) at hr
    rw [Ideal.mem_span_singleton] at hr
    rcases hr with ⟨q, rfl⟩
    rw [smul_eq_mul, show f * (g * q) = q * (f * g) by ring]
    exact I.mul_mem_left q h

/-- Differentiating `L_r^t * Q_r` by a linear form `G ∈ P*` multiplies by `t * (G ∘ L_r)`. -/
lemma apolarAct_linP_quadBlock {k m : ℕ} (g : Fin 2 → K) (r : Fin k) :
    apolarAct
      (MvPolynomial.C (g 0) * MvPolynomial.X (Sum.inl 0) +
        MvPolynomial.C (g 1) * MvPolynomial.X (Sum.inl 1))
      (quadBlock (k := k) (m := m) r) = 0 := by
  unfold quadBlock
  rw [apolarAct_sum_right]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [sq, apolarAct_add_left,
      ← MvPolynomial.smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul,
      apolarAct_smul_left, apolarAct_smul_left,
      apolarAct_X_mul, apolarAct_X_mul,
      apolarAct_X_X, apolarAct_X_X]
  simp

lemma apolarAct_linP_linForm {k m : ℕ} (g L : Fin 2 → K) :
    apolarAct
      (MvPolynomial.C (g 0) * MvPolynomial.X (Sum.inl 0) +
        MvPolynomial.C (g 1) * MvPolynomial.X (Sum.inl 1))
      (linForm (k := k) (m := m) L) =
      MvPolynomial.C (g 0 * L 0 + g 1 * L 1) := by
  unfold linForm
  rw [apolarAct_add_left, apolarAct_add_right, apolarAct_add_right,
      ← MvPolynomial.smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul,
      ← MvPolynomial.smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul,
      apolarAct_smul_left, apolarAct_smul_left, apolarAct_smul_left, apolarAct_smul_left,
      apolarAct_smul_right, apolarAct_smul_right, apolarAct_smul_right, apolarAct_smul_right,
      apolarAct_X_X, apolarAct_X_X, apolarAct_X_X, apolarAct_X_X]
  simp [MvPolynomial.C_add, MvPolynomial.C_mul, MvPolynomial.smul_eq_C_mul]

lemma apolarAct_linP_pow_term {k m : ℕ} (g L : Fin 2 → K) (r : Fin k) :
    ∀ j n : ℕ, j ≤ n →
      apolarAct
        ((MvPolynomial.C (g 0) * MvPolynomial.X (Sum.inl 0) +
          MvPolynomial.C (g 1) * MvPolynomial.X (Sum.inl 1)) ^ j)
        (linForm (k := k) (m := m) L ^ n * quadBlock r) =
        (((n.descFactorial j : ℕ) : K) * (g 0 * L 0 + g 1 * L 1) ^ j) •
          (linForm (k := k) (m := m) L ^ (n - j) * quadBlock r) := by
  let G : MvPolynomial (VarIdx k m) K :=
    MvPolynomial.C (g 0) * MvPolynomial.X (Sum.inl 0) +
      MvPolynomial.C (g 1) * MvPolynomial.X (Sum.inl 1)
  have hG : G.IsHomogeneous 1 := by
    have h0 := (MvPolynomial.isHomogeneous_C (VarIdx k m) (g 0)).mul
      (MvPolynomial.isHomogeneous_X K (Sum.inl 0 : VarIdx k m))
    have h1 := (MvPolynomial.isHomogeneous_C (VarIdx k m) (g 1)).mul
      (MvPolynomial.isHomogeneous_X K (Sum.inl 1 : VarIdx k m))
    simpa [G] using h0.add h1
  intro j
  induction j with
  | zero =>
    intro n _
    simp [apolarAct_one_left]
  | succ j ih =>
    intro n hjn
    rw [apolarAct_pow_succ, ih n (Nat.le_of_succ_le hjn), apolarAct_smul_right]
    have hsub_pos : 1 ≤ n - j := by omega
    obtain ⟨t, ht⟩ : ∃ t, n - j = t + 1 := ⟨n - j - 1, by omega⟩
    have ht_eq : t = n - (j + 1) := by omega
    rw [ht, apolarAct_linear_mul hG, apolarAct_linP_quadBlock, mul_zero, add_zero,
        apolarAct_linear_pow hG, apolarAct_linP_linForm, mul_comm _ (MvPolynomial.C _),
        ← MvPolynomial.smul_eq_C_mul, smul_mul_assoc, smul_mul_assoc, smul_smul, smul_smul, ht_eq]
    congr 1
    rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
    have ht1 : n - (j + 1) + 1 = n - j := by omega
    rw [ht1]
    ring

/-- Proposition 2.3: Colon-ideal reduction from all degrees `d ≥ 4` to `d = 3`. -/
theorem proof_prop_2_3_reduction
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
      schemeReg (naturalIdealZ (m := m) L) = max 2 (k - 1)) := by
  classical
  have hZ := proof_lem_2_1_natural_Z (K := K) (d := d) (by omega) (by omega) hm L hL
  -- Step 1: Pick G = g₀ Y₀ + g₁ Y₁ ∈ P* with g₀ L_r 0 + g₁ L_r 1 ≠ 0 for all r.
  let avoidL : Fin k → Submodule K (Fin 2 → K) := fun r =>
    LinearMap.ker (Fintype.linearCombination K (L r))
  have havoidL : ∀ W ∈ Finset.univ.image avoidL, W ≠ ⊤ := by
    intro W hW htop
    rcases Finset.mem_image.mp hW with ⟨r, _, rfl⟩
    have hLr : L r ≠ 0 := hL.1 r
    apply hLr
    ext a
    have hmem : (Pi.single a (1 : K) : Fin 2 → K) ∈ avoidL r := by rw [htop]; trivial
    have h0 : L r a = 0 := by
      have h1 : (∑ x : Fin 2, (Pi.single a (1 : K) : Fin 2 → K) x • L r x) = 0 := hmem
      simpa [Pi.single_apply] using h1
    exact h0
  obtain ⟨g, hg⟩ := exists_notMem_biUnion_proper_subspaces (Finset.univ.image avoidL) havoidL
  have hg_ne : ∀ r : Fin k, g 0 * L r 0 + g 1 * L r 1 ≠ 0 := by
    intro r h0
    apply hg (avoidL r) (Finset.mem_image_of_mem _ (Finset.mem_univ r))
    change ∑ a : Fin 2, g a * L r a = 0
    simpa [Fin.sum_univ_two] using h0
  let G : MvPolynomial (VarIdx k m) K :=
    MvPolynomial.C (g 0) * MvPolynomial.X (Sum.inl 0) +
      MvPolynomial.C (g 1) * MvPolynomial.X (Sum.inl 1)
  have hG : G.IsHomogeneous 1 := by
    have h0 := (MvPolynomial.isHomogeneous_C (VarIdx k m) (g 0)).mul
      (MvPolynomial.isHomogeneous_X K (Sum.inl 0 : VarIdx k m))
    have h1 := (MvPolynomial.isHomogeneous_C (VarIdx k m) (g 1)).mul
      (MvPolynomial.isHomogeneous_X K (Sum.inl 1 : VarIdx k m))
    simpa [G] using h0.add h1
  -- Step 2: Differentiate formF d L by G^(d - 3) and diagonally rescale to formF 3 L.
  let c : Fin k → K := fun r =>
    (((d - 2).descFactorial (d - 3) : ℕ) : K) * (g 0 * L r 0 + g 1 * L r 1) ^ (d - 3)
  have hc_ne : ∀ r : Fin k, c r ≠ 0 := by
    intro r
    have hfac : ((d - 2).descFactorial (d - 3) : ℕ) ≠ 0 := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      exact mul_ne_zero (Nat.factorial_ne_zero _) (Nat.choose_pos (by omega)).ne'
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hfac) (pow_ne_zero _ (hg_ne r))
  have hderiv : apolarAct (G ^ (d - 3)) (formF (m := m) d L) =
      ∑ r : Fin k, c r • (linForm (m := m) (L r) * quadBlock r) := by
    unfold formF
    rw [apolarAct_sum_right]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [apolarAct_linP_pow_term g (L r) r (d - 3) (d - 2) (by omega)]
    have h1 : d - 2 - (d - 3) = 1 := by omega
    rw [h1, pow_one]
  -- Choose square roots s_r with s_r^2 = (c r)⁻¹ since K is algebraically closed.
  have hsqrt : ∀ r : Fin k, ∃ s : K, s ^ 2 = (c r)⁻¹ := fun r =>
    IsAlgClosed.exists_pow_nat_eq (c r)⁻¹ (by norm_num)
  let s : Fin k → K := fun r => Classical.choose (hsqrt r)
  have hs_sq : ∀ r : Fin k, s r ^ 2 = (c r)⁻¹ := fun r => Classical.choose_spec (hsqrt r)
  have hs_ne : ∀ r : Fin k, s r ≠ 0 := fun r h0 => by
    have := hs_sq r; rw [h0, zero_pow (by norm_num)] at this
    exact inv_ne_zero (hc_ne r) this.symm
  let σ : VarIdx k m → K := Sum.elim (fun _ => 1) (fun p => s p.1)
  have hσ_ne : ∀ a : VarIdx k m, σ a ≠ 0 := by
    rintro (a | ⟨r, i⟩)
    · exact one_ne_zero
    · exact hs_ne r
  have hscale_F : diagScale σ (apolarAct (G ^ (d - 3)) (formF (m := m) d L)) =
      formF (m := m) 3 L := by
    rw [hderiv, map_sum]
    unfold formF
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_smul, map_mul]
    have hL_fix : diagScale σ (linForm (m := m) (L r)) = linForm (m := m) (L r) := by
      simp [linForm, diagScale, σ]
    have hQ_scale : diagScale σ (quadBlock (k := k) (m := m) r) = s r ^ 2 • quadBlock r := by
      unfold quadBlock
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [diagScale, σ, mul_pow, MvPolynomial.smul_eq_C_mul]
    rw [hL_fix, hQ_scale, mul_smul_comm, smul_smul, hs_sq r, mul_inv_cancel₀ (hc_ne r),
        one_smul, show 3 - 2 = 1 by rfl, pow_one]
  -- Step 3: Any 0-dim apolar scheme I of formF d L yields colon ideal I' and scaled J apolar to formF 3 L.
  have hF3_ne : formF (m := m) 3 L ≠ 0 := by
    intro h0
    let r₀ : Fin k := ⟨0, by omega⟩
    let i₀ : Fin m := ⟨0, hm⟩
    have hL0 : L r₀ ≠ 0 := hL.1 r₀
    obtain ⟨a, ha⟩ : ∃ a : Fin 2, L r₀ a ≠ 0 := by
      by_contra hall; push Not at hall; exact hL0 (funext hall)
    let α : VarIdx k m →₀ ℕ := Finsupp.single (Sum.inl a) 1 + Finsupp.single (Sum.inr (r₀, i₀)) 2
    have hcoeff : (formF (m := m) 3 L).coeff α = L r₀ a := by
      unfold formF linForm quadBlock
      rw [MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single r₀]
      · rw [show 3 - 2 = 1 by rfl, pow_one, Finset.mul_sum, MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single i₀]
        · rw [add_mul]
          have hadd : ∀ p q : MvPolynomial (VarIdx k m) K, (p + q).coeff α = p.coeff α + q.coeff α :=
            fun p q => by simp
          rw [hadd]
          have hterm : ∀ b : Fin 2,
              (MvPolynomial.C (L r₀ b) * MvPolynomial.X (Sum.inl b) *
                MvPolynomial.X (Sum.inr (r₀, i₀)) ^ 2).coeff α =
                if b = a then L r₀ b else 0 := by
            intro b
            have hmon : MvPolynomial.C (L r₀ b) * MvPolynomial.X (Sum.inl b) *
                MvPolynomial.X (Sum.inr (r₀, i₀)) ^ 2 =
                MvPolynomial.monomial
                  (Finsupp.single (Sum.inl b) 1 + Finsupp.single (Sum.inr (r₀, i₀)) 2) (L r₀ b) := by
              rw [MvPolynomial.X, MvPolynomial.X, sq, MvPolynomial.monomial_mul_monomial,
                  MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial,
                  ← Finsupp.single_add]
              simp
            rw [hmon, MvPolynomial.coeff_monomial]
            split_ifs with heq hba hba
            · rfl
            · exfalso; apply hba
              have h1 := congrArg (fun f : VarIdx k m →₀ ℕ => f (Sum.inl b)) heq
              simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, α] at h1
              have hne : (Sum.inl b : VarIdx k m) ≠ Sum.inr (r₀, i₀) := by simp
              simp only [Finsupp.single_eq_of_ne hne, add_zero] at h1
              by_contra hne2
              have hne3 : (Sum.inl b : VarIdx k m) ≠ Sum.inl a := by simp [hne2]
              simp [Finsupp.single_eq_of_ne hne3] at h1
            · subst hba; exact absurd rfl heq
            · rfl
          rw [hterm 0, hterm 1]
          fin_cases a <;> simp
        · intro i _ hi
          rw [add_mul]
          have hadd : ∀ p q : MvPolynomial (VarIdx k m) K, (p + q).coeff α = p.coeff α + q.coeff α :=
            fun p q => by simp
          rw [hadd]
          have h0i : ∀ b : Fin 2,
              (MvPolynomial.C (L r₀ b) * MvPolynomial.X (Sum.inl b) *
                MvPolynomial.X (Sum.inr (r₀, i)) ^ 2).coeff α = 0 := by
            intro b
            have hmon : MvPolynomial.C (L r₀ b) * MvPolynomial.X (Sum.inl b) *
                MvPolynomial.X (Sum.inr (r₀, i)) ^ 2 =
                MvPolynomial.monomial
                  (Finsupp.single (Sum.inl b) 1 + Finsupp.single (Sum.inr (r₀, i)) 2) (L r₀ b) := by
              rw [MvPolynomial.X, MvPolynomial.X, sq, MvPolynomial.monomial_mul_monomial,
                  MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial,
                  ← Finsupp.single_add]
              simp
            rw [hmon, MvPolynomial.coeff_monomial, ite_eq_right_iff]
            intro heq
            have h1 := congrArg (fun f : VarIdx k m →₀ ℕ => f (Sum.inr (r₀, i))) heq
            simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, α] at h1
            have hne1 : (Sum.inr (r₀, i) : VarIdx k m) ≠ Sum.inl b := by simp
            have hne2 : (Sum.inr (r₀, i) : VarIdx k m) ≠ Sum.inl a := by simp
            have hne3 : (Sum.inr (r₀, i) : VarIdx k m) ≠ Sum.inr (r₀, i₀) := by simp [hi]
            simp [Finsupp.single_eq_of_ne hne1, Finsupp.single_eq_of_ne hne2,
                  Finsupp.single_eq_of_ne hne3] at h1
          rw [h0i 0, h0i 1, add_zero]
        · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
      · intro r _ hr
        rw [show 3 - 2 = 1 by rfl, pow_one, Finset.mul_sum, MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [add_mul]
        have hadd : ∀ p q : MvPolynomial (VarIdx k m) K, (p + q).coeff α = p.coeff α + q.coeff α :=
          fun p q => by simp
        rw [hadd]
        have h0r : ∀ b : Fin 2,
            (MvPolynomial.C (L r b) * MvPolynomial.X (Sum.inl b) *
              MvPolynomial.X (Sum.inr (r, i)) ^ 2).coeff α = 0 := by
          intro b
          have hmon : MvPolynomial.C (L r b) * MvPolynomial.X (Sum.inl b) *
              MvPolynomial.X (Sum.inr (r, i)) ^ 2 =
              MvPolynomial.monomial
                (Finsupp.single (Sum.inl b) 1 + Finsupp.single (Sum.inr (r, i)) 2) (L r b) := by
            rw [MvPolynomial.X, MvPolynomial.X, sq, MvPolynomial.monomial_mul_monomial,
                MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial,
                ← Finsupp.single_add]
            simp
          rw [hmon, MvPolynomial.coeff_monomial, ite_eq_right_iff]
          intro heq
          have h1 := congrArg (fun f : VarIdx k m →₀ ℕ => f (Sum.inr (r, i))) heq
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, α] at h1
          have hne1 : (Sum.inr (r, i) : VarIdx k m) ≠ Sum.inl b := by simp
          have hne2 : (Sum.inr (r, i) : VarIdx k m) ≠ Sum.inl a := by simp
          have hne3 : (Sum.inr (r, i) : VarIdx k m) ≠ Sum.inr (r₀, i₀) := by simp [hr]
          simp [Finsupp.single_eq_of_ne hne1, Finsupp.single_eq_of_ne hne2,
                Finsupp.single_eq_of_ne hne3] at h1
        rw [h0r 0, h0r 1, add_zero]
      · intro hnot; exact absurd (Finset.mem_univ r₀) hnot
    rw [h0] at hcoeff
    exact ha (by simpa using hcoeff.symm)
  have hcolon_step : ∀ I : Ideal (MvPolynomial (VarIdx k m) K),
      IsZeroDimScheme I → IsApolar I (formF (m := m) d L) →
      let I' := I.colon (Ideal.span ({G ^ (d - 3)} : Set (MvPolynomial (VarIdx k m) K)))
      let e := diagScaleEquiv (fun a => (σ a)⁻¹) (fun a => inv_ne_zero (hσ_ne a))
      let J := I'.map e.toRingHom
      I ≤ I' ∧ IsZeroDimScheme I' ∧ IsZeroDimScheme J ∧
      IsApolar J (formF (m := m) 3 L) ∧
      schemeLen J = schemeLen I' ∧ schemeLen I' ≤ schemeLen I := by
    intro I hI hIap I' e J
    have hle : I ≤ I' := fun f hf => by
      rw [mem_colon_span_singleton]
      exact I.mul_mem_right _ hf
    have hI'_hom : IsHomogeneousIdeal I' := by
      intro f hf j
      rw [mem_colon_span_singleton] at hf ⊢
      have hGpow : (G ^ (d - 3)).IsHomogeneous (d - 3) := by
        simpa using hG.pow (d - 3)
      have hcomp_mul : MvPolynomial.homogeneousComponent (j + (d - 3)) (f * G ^ (d - 3)) =
          MvPolynomial.homogeneousComponent j f * G ^ (d - 3) := by
        conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent f]
        rw [Finset.sum_mul, map_sum]
        by_cases hj : j < f.totalDegree + 1
        · rw [Finset.sum_eq_single j]
          · exact MvPolynomial.homogeneousComponent_eq_self
              ((MvPolynomial.homogeneousComponent_isHomogeneous j f).mul hGpow)
          · intro i _ hij
            have hdeg := (MvPolynomial.homogeneousComponent_isHomogeneous i f).mul hGpow
            rw [MvPolynomial.homogeneousComponent_of_mem
                ((MvPolynomial.mem_homogeneousSubmodule (i + (d - 3)) _).mpr hdeg)]
            have hne : j ≠ i := Ne.symm hij
            simp [hne]
          · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
        · rw [MvPolynomial.homogeneousComponent_eq_zero j f (by omega), zero_mul]
          refine Finset.sum_eq_zero fun i hi => ?_
          have hi' := Finset.mem_range.mp hi
          have hdeg := (MvPolynomial.homogeneousComponent_isHomogeneous i f).mul hGpow
          rw [MvPolynomial.homogeneousComponent_of_mem
              ((MvPolynomial.mem_homogeneousSubmodule (i + (d - 3)) _).mpr hdeg)]
          have hne : j ≠ i := by omega
          simp [hne]
      rw [← hcomp_mul]
      exact hI.1 _ hf (j + (d - 3))
    have hI'_sat : IsSaturated I' := by
      intro h ha
      rw [mem_colon_span_singleton]
      apply hI.2.1
      intro a
      obtain ⟨t, ht⟩ := ha a
      rw [mem_colon_span_singleton] at ht
      refine ⟨t, ?_⟩
      rwa [← mul_assoc]
    have hI'_ap : IsApolar I' (apolarAct (G ^ (d - 3)) (formF (m := m) d L)) := by
      intro h hh
      rw [mem_colon_span_singleton] at hh
      rw [← apolarAct_mul]
      exact hIap _ hh
    have hI'_ne_top : I' ≠ ⊤ := by
      intro htop
      have h1 : (1 : MvPolynomial (VarIdx k m) K) ∈ I' := by rw [htop]; trivial
      have h0 : apolarAct (G ^ (d - 3)) (formF (m := m) d L) = 0 := by
        simpa [apolarAct_one_left] using hI'_ap 1 h1
      have hF0 : formF (m := m) 3 L = 0 := by rw [← hscale_F, h0, map_zero]
      exact hF3_ne hF0
    have hHF_le : ∀ j, hilbertFn I' j ≤ schemeLen I := by
      intro j
      have hle_j : hilbertFn I' j ≤ hilbertFn I j := by
        have hsub : idealDeg I j ≤ idealDeg I' j := fun f hf => hle hf
        exact LinearMap.finrank_le_finrank_of_surjective
          (f := Submodule.factor hsub) (Submodule.factor_surjective hsub)
      exact le_trans hle_j (hilbertFn_le_schemeLen hI j)
    obtain ⟨y₀', _, hnzd'⟩ := exists_linear_nzd hI'_sat hI'_ne_top ∅ (by simp)
    have hy₀'_hom : y₀'.1.IsHomogeneous 1 :=
      (MvPolynomial.mem_homogeneousSubmodule 1 y₀'.1).mp y₀'.2
    obtain ⟨L', N', hN', hL'le⟩ := nat_mono_bdd_eventually_const (hilbertFn I')
      (hilbertFn_le_succ_of_nzd hy₀'_hom hnzd') (schemeLen I) hHF_le
    have hHF0 : 1 ≤ hilbertFn I' 0 := by
      have h1not : (1 : MvPolynomial (VarIdx k m) K) ∉ I' := fun h1 =>
        hI'_ne_top (Ideal.eq_top_of_isUnit_mem I' h1 isUnit_one)
      have hne0 : (Submodule.Quotient.mk (p := idealDeg I' 0)
          ⟨1, (MvPolynomial.mem_homogeneousSubmodule 0 _).mpr
            (MvPolynomial.isHomogeneous_one (VarIdx k m) K)⟩ :
          (MvPolynomial.homogeneousSubmodule (VarIdx k m) K 0) ⧸ idealDeg I' 0) ≠ 0 := by
        intro h0
        exact h1not ((Submodule.Quotient.mk_eq_zero (idealDeg I' 0)).mp h0)
      have : Nontrivial ((MvPolynomial.homogeneousSubmodule (VarIdx k m) K 0) ⧸ idealDeg I' 0) :=
        ⟨⟨_, 0, hne0⟩⟩
      exact Module.finrank_pos
    have hL'_pos : 0 < L' := by
      have hmono0 : hilbertFn I' 0 ≤ hilbertFn I' N' :=
        hilbertFn_mono_of_nzd hy₀'_hom hnzd' (Nat.zero_le N')
      rw [hN' N' le_rfl] at hmono0
      omega
    have hI'_zd : IsZeroDimScheme I' := ⟨hI'_hom, hI'_sat, L', N', hL'_pos, hN'⟩
    have hlen'_eq : schemeLen I' = L' := schemeLen_eq_of_eventually hL'_pos hN'
    have hpres := diagScaleEquiv_preserves_scheme (fun a => (σ a)⁻¹)
      (fun a => inv_ne_zero (hσ_ne a)) I'
    obtain ⟨hJ_zd, hJ_len⟩ := hpres.2.2.2.1 hI'_zd
    have hJ_ap : IsApolar J (formF (m := m) 3 L) := by
      intro h hh
      rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective] at hh
      rcases hh with ⟨g', hg', rfl⟩
      rw [← hscale_F]
      change apolarAct (diagScale (fun a => (σ a)⁻¹) g')
        (diagScale σ (apolarAct (G ^ (d - 3)) (formF (m := m) d L))) = 0
      rw [apolarAct_diagScale σ hσ_ne, hI'_ap g' hg', map_zero]
    exact ⟨hle, hI'_zd, hJ_zd, hJ_ap, hJ_len, by rw [hlen'_eq]; exact hL'le⟩
  -- Step 4: Exact cactus rank cr(F_d) = k(m + 2).
  have hcr_d : cactusRank (formF (m := m) d L) = k * (m + 2) := by
    apply le_antisymm hZ.2.2.2.2.1
    refine le_csInf ⟨k * (m + 2), naturalIdealZ L, hZ.2.1, hZ.2.2.2.1, hZ.2.2.1⟩ ?_
    rintro M ⟨I, hI, hIap, rfl⟩
    obtain ⟨_, _, hJ_zd, hJ_ap, hJ_len, hlen_le⟩ := hcolon_step I hI hIap
    have hcr3_le : cactusRank (formF (m := m) 3 L) ≤ schemeLen (I.colon (Ideal.span {G ^ (d - 3)}) |>.map
        (diagScaleEquiv (fun a => (σ a)⁻¹) (fun a => inv_ne_zero (hσ_ne a))).toRingHom) :=
      Nat.sInf_le ⟨_, hJ_zd, hJ_ap, rfl⟩
    rw [h3.1, hJ_len] at hcr3_le
    exact le_trans hcr3_le hlen_le
  -- Step 5: Transfer support, local (1, m, 1) classification, and regularity to every minimal I.
  refine ⟨hcr_d, fun I hImin => ?_, ⟨hZ.2.1, hZ.2.2.2.1, by rw [hZ.2.2.1, hcr_d]⟩, hZ.2.2.2.2.2.2.2.2⟩
  obtain ⟨hI_zd, hI_ap, hI_len⟩ := hImin
  rw [hcr_d] at hI_len
  set I' := I.colon (Ideal.span ({G ^ (d - 3)} : Set (MvPolynomial (VarIdx k m) K)))
  set e := diagScaleEquiv (fun a => (σ a)⁻¹) (fun a => inv_ne_zero (hσ_ne a))
  set J := I'.map e.toRingHom
  obtain ⟨hle, hI'_zd, hJ_zd, hJ_ap, hJ_len, hlen_le⟩ := hcolon_step I hI_zd hI_ap
  change schemeLen J = schemeLen I' at hJ_len
  change schemeLen I' ≤ schemeLen I at hlen_le
  have hJ_len_ge : k * (m + 2) ≤ schemeLen J := by
    rw [← h3.1]
    exact Nat.sInf_le ⟨J, hJ_zd, hJ_ap, rfl⟩
  have hlen'_eq : schemeLen I = schemeLen I' := by omega
  have hI_eq_I' : I = I' := eq_of_le_of_schemeLen_eq hI_zd hI'_zd hle hlen'_eq
  have hJ_min : IsMinimalApolar J (formF (m := m) 3 L) :=
    ⟨hJ_zd, hJ_ap, by rw [h3.1]; omega⟩
  obtain ⟨hJ_supp, compJ, hJ_inf, hcompJ⟩ := h3.2 J hJ_min
  -- Map J and compJ back via e_back := diagScaleEquiv σ hσ_ne!
  let e_back := diagScaleEquiv σ hσ_ne
  have he_back_e : ∀ x, e_back (e x) = x := by
    intro x
    change diagScale σ (diagScale (fun a => (σ a)⁻¹) x) = x
    have hcomp := diagScale_comp σ (fun a => (σ a)⁻¹)
    have h1 : (fun a => σ a * (σ a)⁻¹) = (fun _ => (1 : K)) :=
      funext fun a => mul_inv_cancel₀ (hσ_ne a)
    rw [h1, diagScale_one] at hcomp
    exact AlgHom.congr_fun hcomp x
  have he_e_back : ∀ x, e (e_back x) = x := by
    intro x
    change diagScale (fun a => (σ a)⁻¹) (diagScale σ x) = x
    have hcomp := diagScale_comp (fun a => (σ a)⁻¹) σ
    have h1 : (fun a => (σ a)⁻¹ * σ a) = (fun _ => (1 : K)) :=
      funext fun a => inv_mul_cancel₀ (hσ_ne a)
    rw [h1, diagScale_one] at hcomp
    exact AlgHom.congr_fun hcomp x
  have hσ_fix : ∀ r : Fin k, (fun a : VarIdx k m => σ a * pointVec (m := m) (L r) a) =
      pointVec (m := m) (L r) := by
    intro r; ext (a | p) <;> simp [σ, pointVec]
  have hσ_inv_fix : ∀ r : Fin k, (fun a : VarIdx k m => (σ a)⁻¹ * pointVec (m := m) (L r) a) =
      pointVec (m := m) (L r) := by
    intro r; ext (a | p) <;> simp [σ, pointVec]
  have hJ_back : J.map e_back.toRingHom = I := by
    rw [hI_eq_I']
    ext f
    rw [Ideal.mem_map_iff_of_surjective e_back.toRingHom e_back.surjective]
    constructor
    · rintro ⟨g, hg, rfl⟩
      rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective] at hg
      rcases hg with ⟨h, hh, rfl⟩
      simpa [he_back_e] using hh
    · intro hf
      refine ⟨e f, Ideal.mem_map_of_mem _ hf, he_back_e f⟩
  have hpres_back := diagScaleEquiv_preserves_scheme σ hσ_ne J
  have hI_supp : ∀ v, InSupport I v ↔ ∃ r : Fin k, ∃ c : K, c ≠ 0 ∧ v = c • pointVec (L r) := by
    intro v
    rw [← hJ_back, hpres_back.2.2.2.2.1 v, hJ_supp]
    constructor
    · rintro ⟨r, c₀, hc₀, hv⟩
      refine ⟨r, c₀, hc₀, ?_⟩
      ext a
      have ha := congrFun hv a
      have hinv := congrArg (fun x => (σ a)⁻¹ * x) ha
      simp only [Pi.smul_apply, smul_eq_mul] at hinv
      rw [← mul_assoc, inv_mul_cancel₀ (hσ_ne a), one_mul] at hinv
      rw [hinv]
      have hfix := congrFun (hσ_inv_fix r) a
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination c₀ * hfix
    · rintro ⟨r, c₀, hc₀, rfl⟩
      refine ⟨r, c₀, hc₀, ?_⟩
      ext a
      have hfix := congrFun (hσ_fix r) a
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination c₀ * hfix
  let compI : Fin k → Ideal (MvPolynomial (VarIdx k m) K) :=
    fun r => (compJ r).map e_back.toRingHom
  have hI_inf : I = ⨅ r : Fin k, compI r := by
    rw [← hJ_back, hJ_inf]
    ext f
    simp only [Ideal.mem_iInf, compI]
    constructor
    · intro hf r
      rw [Ideal.mem_map_iff_of_surjective e_back.toRingHom e_back.surjective] at hf ⊢
      rcases hf with ⟨g, hg, rfl⟩
      exact ⟨g, Ideal.mem_iInf.mp hg r, rfl⟩
    · intro hf
      have hmem : e f ∈ ⨅ r : Fin k, compJ r := by
        rw [Ideal.mem_iInf]
        intro r
        have hfr := hf r
        rw [Ideal.mem_map_iff_of_surjective e_back.toRingHom e_back.surjective] at hfr
        rcases hfr with ⟨g, hg, hgf⟩
        have hgeq : g = e f := by
          have := congrArg e hgf
          simpa [he_e_back] using this
        rwa [← hgeq]
      rw [← he_back_e f]
      exact Ideal.mem_map_of_mem _ hmem
  have hcompI : ∀ r : Fin k,
      IsLocalSchemeAt (compI r) (pointVec (L r)) ∧
      schemeLen (compI r) = m + 2 ∧
      IsLocalGorenstein1m1 (compI r) (pointVec (L r)) m := by
    intro r
    have hpr := diagScaleEquiv_preserves_scheme σ hσ_ne (compJ r)
    obtain ⟨hlocJ, hlenJ, hgorJ⟩ := hcompJ r
    obtain ⟨hzdI, hlenI⟩ := hpr.2.2.2.1 hlocJ.1
    refine ⟨⟨hzdI, fun w => ?_⟩, by rw [hlenI, hlenJ], ?_⟩
    · rw [hpr.2.2.2.2.1 w, hlocJ.2]
      constructor
      · rintro ⟨c₀, hc₀, hw⟩
        refine ⟨c₀, hc₀, ?_⟩
        ext a
        have ha := congrFun hw a
        have hinv := congrArg (fun x => (σ a)⁻¹ * x) ha
        simp only [Pi.smul_apply, smul_eq_mul] at hinv
        rw [← mul_assoc, inv_mul_cancel₀ (hσ_ne a), one_mul] at hinv
        rw [hinv]
        have hfix := congrFun (hσ_inv_fix r) a
        simp only [Pi.smul_apply, smul_eq_mul]
        linear_combination c₀ * hfix
      · rintro ⟨c₀, hc₀, rfl⟩
        refine ⟨c₀, hc₀, ?_⟩
        ext a
        have hfix := congrFun (hσ_fix r) a
        simp only [Pi.smul_apply, smul_eq_mul]
        linear_combination c₀ * hfix
    · apply hpr.2.2.2.2.2 (pointVec (L r)) m
      rwa [hσ_fix r]
  have hsub := proof_lem_2_2_subscheme (K := K) (by omega) L hL I hI_zd
    (fun r => (hI_supp (pointVec (L r))).mpr ⟨r, 1, one_ne_zero, (one_smul K _).symm⟩)
  exact ⟨hI_supp, ⟨compI, hI_inf, hcompI⟩, hsub.1, hsub.2⟩

end Lem22AndProp23

end Apolar071

end
