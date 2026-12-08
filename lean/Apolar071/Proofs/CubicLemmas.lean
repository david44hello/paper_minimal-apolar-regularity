/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Apolar071.Defs.Counterexample
public import Apolar071.Proofs.ArtinianDualityAndReduction
public import Apolar071.Proofs.CoreAlgebraicLemmas
public import Apolar071.Proofs.LocalRingAndPrimaryDecomp
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Core Cubic Lemmas (Lemmas 3.1--3.5) and Apolarity / Hessian Infrastructure

Contains:
1. Exact apolar calculus for `linP`, `linU`, `quadBlock`, `formF 3 L`, `hessianUMatrix`,
   `essentialSpace`, `compUImage`, and `privateAnn`.
2. Orthogonal complement helpers on `α → K`.
3. Complete unconditional proofs of Lemmas 3.1, 3.2(3), 3.3, 3.4, and 3.5.
-/

public section

namespace Apolar071

universe u v

section CubicHelpers

variable {K : Type u} [Field K]

/-! ### 1. Orthogonal complement helper on `α → K` -/

noncomputable def orthSub {α : Type*} [Fintype α] (W : Submodule K (α → K)) :
    Submodule K (α → K) where
  carrier := {ξ | ∀ u ∈ W, dotProduct ξ u = 0}
  add_mem' := fun h1 h2 u hu => by rw [add_dotProduct, h1 u hu, h2 u hu, add_zero]
  zero_mem' := fun u _ => by simp
  smul_mem' := fun c ξ h u hu => by rw [smul_dotProduct, h u hu, smul_zero]

lemma mem_orthSub {α : Type*} [Fintype α] {W : Submodule K (α → K)} {ξ : α → K} :
    ξ ∈ orthSub W ↔ ∀ u ∈ W, dotProduct ξ u = 0 := Iff.rfl

lemma finrank_orthSub_add {α : Type*} [Fintype α] [DecidableEq α] (W : Submodule K (α → K)) :
    Module.finrank K (orthSub W) + Module.finrank K W = Fintype.card α := by
  let Ψ : (α → K) →ₗ[K] (W →ₗ[K] K) :=
    { toFun := fun ξ =>
        { toFun := fun u => dotProduct ξ u.1
          map_add' := fun u1 u2 => dotProduct_add ξ u1.1 u2.1
          map_smul' := fun c u => by simp [dotProduct_smul] }
      map_add' := fun ξ1 ξ2 => by ext u; exact add_dotProduct ξ1 ξ2 u.1
      map_smul' := fun c ξ => by ext u; simp [smul_dotProduct] }
  have hker : LinearMap.ker Ψ = orthSub W := by
    ext ξ
    rw [LinearMap.mem_ker, LinearMap.ext_iff]
    exact Subtype.forall
  have hsurj : Function.Surjective Ψ := by
    intro f
    obtain ⟨U, hU⟩ := Submodule.exists_isCompl W
    let g : (α → K) →ₗ[K] K := f.comp (Submodule.projectionOnto W U hU)
    refine ⟨fun a => g (Pi.single a 1), ?_⟩
    ext ⟨u, hu⟩
    change dotProduct (fun a => g (Pi.single a 1)) u = f ⟨u, hu⟩
    have hu_eq : u = ∑ a : α, u a • Pi.single a (1 : K) := by
      ext b
      simp [Finset.sum_apply, Pi.single_apply]
    have hg_u : g u = dotProduct (fun a => g (Pi.single a 1)) u := by
      conv_lhs => rw [hu_eq]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, dotProduct]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [← hg_u]
    simp [g, Submodule.projectionOnto_apply_left hU ⟨u, hu⟩]
  have hrn := LinearMap.finrank_range_add_finrank_ker Ψ
  have hWdual : Module.finrank K (W →ₗ[K] K) = Module.finrank K W := by
    have e := (Module.finBasis K W).dualBasis.equivFun
    simp [e.finrank_eq]
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hWdual, hker, Module.finrank_pi] at hrn
  omega

lemma orthSub_orthSub {α : Type*} [Fintype α] [DecidableEq α] (W : Submodule K (α → K)) :
    orthSub (orthSub W) = W := by
  have hle : W ≤ orthSub (orthSub W) := fun u hu ξ hξ => by
    rw [dotProduct_comm]
    exact hξ u hu
  symm
  apply Submodule.eq_of_le_of_finrank_eq hle
  have h1 := finrank_orthSub_add W
  have h2 := finrank_orthSub_add (orthSub W)
  omega

lemma eq_top_of_orthSub_eq_bot {α : Type*} [Fintype α] [DecidableEq α]
    {W : Submodule K (α → K)} (h : orthSub W = ⊥) : W = ⊤ := by
  have h1 := finrank_orthSub_add W
  rw [h, finrank_bot, zero_add] at h1
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_pi]
  exact h1

lemma finrank_iSup_le_sum {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {β : Type*} [Fintype β] (S : β → Submodule K V) :
    Module.finrank K ↥(⨆ b : β, S b) ≤ ∑ b : β, Module.finrank K (S b) := by
  classical
  have h : ∀ s : Finset β, Module.finrank K ↥(⨆ b ∈ s, S b) ≤ ∑ b ∈ s, Module.finrank K (S b) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hsup : (⨆ b ∈ insert a s, S b) = S a ⊔ (⨆ b ∈ s, S b) := by simp [iSup_or, iSup_sup_eq]
      rw [hsup]
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq (S a) (⨆ b ∈ s, S b)
      omega
  have htop : (⨆ b ∈ (Finset.univ : Finset β), S b) = ⨆ b : β, S b := by simp
  rw [← htop]
  exact h Finset.univ

/-! ### 2. `linP`, `linU`, `linVec`, and `formF 3 L` apolarity calculus -/

@[expose] noncomputable def linP {k m : ℕ} (x : Fin 2 → K) : MvPolynomial (VarIdx k m) K :=
  MvPolynomial.C (x 0) * MvPolynomial.X (Sum.inl 0) +
    MvPolynomial.C (x 1) * MvPolynomial.X (Sum.inl 1)

@[expose] noncomputable def linVec {ι : Type v} [Fintype ι] (v : ι → K) : MvPolynomial ι K :=
  ∑ a : ι, MvPolynomial.C (v a) * MvPolynomial.X a

lemma linP_isHomogeneous {k m : ℕ} (x : Fin 2 → K) : (linP (k := k) (m := m) x).IsHomogeneous 1 := by
  unfold linP
  exact ((MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X _ _)).add
    ((MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X _ _))

lemma linU_isHomogeneous {k m : ℕ} (ξ : Fin k × Fin m → K) :
    (linU (K := K) ξ).IsHomogeneous 1 := by
  unfold linU
  apply MvPolynomial.IsHomogeneous.sum
  intro p _
  simpa using (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X _ _)

lemma linVec_isHomogeneous {ι : Type v} [Fintype ι] (v : ι → K) :
    (linVec v).IsHomogeneous 1 := by
  unfold linVec
  apply MvPolynomial.IsHomogeneous.sum
  intro a _
  simpa using (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X _ _)

lemma linU_add {k m : ℕ} (ξ η : Fin k × Fin m → K) :
    linU (ξ + η) = linU ξ + linU η := by
  unfold linU
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [add_mul]

lemma linU_smul {k m : ℕ} (c : K) (ξ : Fin k × Fin m → K) :
    linU (c • ξ) = MvPolynomial.C c * linU ξ := by
  unfold linU
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [mul_assoc]

lemma linU_single {k m : ℕ} (p : Fin k × Fin m) :
    linU (Pi.single p (1 : K)) = MvPolynomial.X (Sum.inr p) := by
  unfold linU
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hqp; simp [Pi.single_eq_of_ne hqp]
  · intro hp; exact (hp (Finset.mem_univ p)).elim

lemma eval_linU {k m : ℕ} (v : VarIdx k m → K) (ξ : Fin k × Fin m → K) :
    MvPolynomial.eval v (linU ξ) = dotProduct ξ (fun p => v (Sum.inr p)) := by
  simp [linU, dotProduct]

lemma eval_linP {k m : ℕ} (v : VarIdx k m → K) (x : Fin 2 → K) :
    MvPolynomial.eval v (linP x) = x 0 * v (Sum.inl 0) + x 1 * v (Sum.inl 1) := by
  simp [linP]

lemma apolarAct_X_linVec {ι : Type v} [Fintype ι] [DecidableEq ι] (b : ι) (v : ι → K) :
    apolarAct (MvPolynomial.X b) (linVec v) = MvPolynomial.C (v b) := by
  unfold linVec
  rw [apolarAct_sum_right]
  rw [Finset.sum_eq_single b]
  · rw [show MvPolynomial.C (v b) * MvPolynomial.X b = v b • MvPolynomial.X b by
        rw [MvPolynomial.smul_eq_C_mul], apolarAct_smul_right, apolarAct_X_X]
    simp [MvPolynomial.smul_eq_C_mul]
  · intro a _ hab
    rw [show MvPolynomial.C (v a) * MvPolynomial.X a = v a • MvPolynomial.X a by
        rw [MvPolynomial.smul_eq_C_mul], apolarAct_smul_right, apolarAct_X_X]
    simp [hab.symm]
  · intro hb; exact (hb (Finset.mem_univ b)).elim

lemma isHomogeneous_one_eq_sum {ι : Type v} [Fintype ι] [DecidableEq ι]
    {h : MvPolynomial ι K} (hh : h.IsHomogeneous 1) :
    h = ∑ a : ι, MvPolynomial.C (h.coeff (Finsupp.single a 1)) * MvPolynomial.X a := by
  ext α
  rw [MvPolynomial.coeff_sum]
  by_cases hα : α ∈ h.support
  · have hw : ∑ a : ι, α a = 1 := by
      rw [← finsupp_weight_one_eq_sum]
      exact hh (MvPolynomial.mem_support_iff.mp hα)
    have hex : ∃ a : ι, α = Finsupp.single a 1 := by
      have hpos : ∃ a ∈ (Finset.univ : Finset ι), 0 < α a := by
        by_contra hno
        have h0 : ∑ a : ι, α a = 0 := Finset.sum_eq_zero fun a _ => by
          by_contra ha
          exact hno ⟨a, Finset.mem_univ a, Nat.pos_of_ne_zero ha⟩
        omega
      obtain ⟨a, _, ha⟩ := hpos
      refine ⟨a, ?_⟩
      ext b
      by_cases hba : b = a
      · subst hba
        have hle : α b ≤ ∑ x : ι, α x :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
        simp only [Finsupp.single_eq_same]
        omega
      · have hle : α a + α b ≤ ∑ x : ι, α x :=
          Finset.add_le_sum (f := fun x => α x) (s := Finset.univ)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ a) (Finset.mem_univ b) (Ne.symm hba)
        rw [Finsupp.single_eq_of_ne hba]
        omega
    obtain ⟨a, rfl⟩ := hex
    rw [Finset.sum_eq_single a]
    · simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    · intro b _ hba
      simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, Finsupp.single_eq_single_iff, hba]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  · have h0 : h.coeff α = 0 := MvPolynomial.notMem_support_iff.mp hα
    rw [h0]
    symm
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    split_ifs with h1
    · subst h1; simp [h0]
    · simp

lemma apolarAct_linear_linVec {ι : Type v} [Fintype ι] [DecidableEq ι]
    {h : MvPolynomial ι K} (hh : h.IsHomogeneous 1) (v : ι → K) :
    apolarAct h (linVec v) = MvPolynomial.C (MvPolynomial.eval v h) := by
  conv_lhs => rw [isHomogeneous_one_eq_sum hh]
  conv_rhs => rw [isHomogeneous_one_eq_sum hh]
  rw [apolarAct_sum_left, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show MvPolynomial.C (h.coeff (Finsupp.single a 1)) * MvPolynomial.X a =
      h.coeff (Finsupp.single a 1) • MvPolynomial.X a by rw [MvPolynomial.smul_eq_C_mul],
      apolarAct_smul_left, apolarAct_X_linVec, MvPolynomial.smul_eq_C_mul, ← map_mul]
  simp [MvPolynomial.smul_eq_C_mul]

lemma apolarAct_linU_of_isHomogeneous_one {k m : ℕ} (ξ : Fin k × Fin m → K)
    {g : MvPolynomial (VarIdx k m) K} (hg : g.IsHomogeneous 1) :
    apolarAct (linU ξ) g = MvPolynomial.C (dotProduct ξ (projU g)) := by
  have hg_vec : g = linVec (fun a => g.coeff (Finsupp.single a 1)) :=
    isHomogeneous_one_eq_sum hg
  conv_lhs => rw [hg_vec]
  rw [apolarAct_linear_linVec (linU_isHomogeneous ξ), eval_linU]
  rfl

lemma apolarAct_X_inr_linForm {k m : ℕ} (p : Fin k × Fin m) (L : Fin 2 → K) :
    apolarAct (MvPolynomial.X (Sum.inr p)) (linForm (k := k) (m := m) L) = 0 := by
  unfold linForm
  rw [apolarAct_add_right, ← MvPolynomial.smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul,
    apolarAct_smul_right, apolarAct_smul_right, apolarAct_X_X, apolarAct_X_X]
  simp

lemma apolarAct_X_inr_quadBlock {k m : ℕ} (p : Fin k × Fin m) (r : Fin k) :
    apolarAct (MvPolynomial.X (Sum.inr p)) (quadBlock (K := K) (k := k) (m := m) r) =
      if p.1 = r then MvPolynomial.C 2 * MvPolynomial.X (Sum.inr p) else 0 := by
  unfold quadBlock
  rw [apolarAct_sum_right]
  by_cases hpr : p.1 = r
  · simp only [hpr, ↓reduceIte]
    rw [Finset.sum_eq_single p.2]
    · have hp : (r, p.2) = p := Prod.ext hpr.symm rfl
      rw [hp, sq, apolarAct_X_mul, apolarAct_X_X]
      simp only [↓reduceIte, one_mul, mul_one]
      rw [← two_mul, show (2 : MvPolynomial (VarIdx k m) K) = MvPolynomial.C 2 by simp only [map_ofNat]]
    · intro i _ hip
      rw [sq, apolarAct_X_mul, apolarAct_X_X]
      have hne : Sum.inr p ≠ (Sum.inr (r, i) : VarIdx k m) := by
        intro h
        have := Sum.inr.inj h
        exact hip (congrArg Prod.snd this).symm
      simp [hne]
    · intro h; exact (h (Finset.mem_univ p.2)).elim
  · simp only [hpr, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [sq, apolarAct_X_mul, apolarAct_X_X]
    have hne : Sum.inr p ≠ (Sum.inr (r, i) : VarIdx k m) := by
      intro h
      exact hpr (congrArg Prod.fst (Sum.inr.inj h))
    simp [hne]

lemma apolarAct_X_inl_quadBlock {k m : ℕ} (a : Fin 2) (r : Fin k) :
    apolarAct (MvPolynomial.X (Sum.inl a)) (quadBlock (K := K) (k := k) (m := m) r) = 0 := by
  unfold quadBlock
  rw [apolarAct_sum_right]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [sq, apolarAct_X_mul, apolarAct_X_X]
  simp

lemma apolarAct_X_inr_formF3 {k m : ℕ} (L : Fin k → Fin 2 → K) (p : Fin k × Fin m) :
    apolarAct (MvPolynomial.X (Sum.inr p)) (formF (m := m) 3 L) =
      MvPolynomial.C 2 * linForm (L p.1) * MvPolynomial.X (Sum.inr p) := by
  unfold formF
  rw [apolarAct_sum_right]
  rw [Finset.sum_eq_single p.1]
  · simp only [Nat.reduceSub, pow_one]
    rw [apolarAct_X_mul, apolarAct_X_inr_linForm, zero_mul, zero_add, apolarAct_X_inr_quadBlock]
    simp only [↓reduceIte]
    ring
  · intro r _ hrp
    simp only [Nat.reduceSub, pow_one]
    rw [apolarAct_X_mul, apolarAct_X_inr_linForm, zero_mul, zero_add, apolarAct_X_inr_quadBlock]
    simp [Ne.symm hrp]
  · intro h; exact (h (Finset.mem_univ p.1)).elim

lemma apolarAct_linU_formF3 {k m : ℕ} (L : Fin k → Fin 2 → K) (ξ : Fin k × Fin m → K) :
    apolarAct (linU ξ) (formF (m := m) 3 L) =
      ∑ p : Fin k × Fin m, MvPolynomial.C (2 * ξ p) * linForm (L p.1) * MvPolynomial.X (Sum.inr p) := by
  unfold linU
  rw [apolarAct_sum_left]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← MvPolynomial.smul_eq_C_mul, apolarAct_smul_left, apolarAct_X_inr_formF3,
    MvPolynomial.smul_eq_C_mul, map_mul]
  ring

lemma apolarAct_X_inr_X_inr_linForm_X_inr {k m : ℕ} (p q s : Fin k × Fin m) (L : Fin 2 → K) :
    apolarAct (MvPolynomial.X (Sum.inr p) * MvPolynomial.X (Sum.inr q))
      (linForm (k := k) (m := m) L * MvPolynomial.X (Sum.inr s)) = 0 := by
  rw [apolarAct_mul, apolarAct_X_mul, apolarAct_X_inr_linForm, zero_mul, zero_add, apolarAct_X_X]
  split_ifs
  · rw [mul_one, apolarAct_X_inr_linForm]
  · rw [mul_zero, apolarAct_zero_right]

lemma apolarAct_linU_linU_linU_formF3 {k m : ℕ} (L : Fin k → Fin 2 → K)
    (ξ η ζ : Fin k × Fin m → K) :
    apolarAct (linU ξ * linU η * linU ζ) (formF (m := m) 3 L) = 0 := by
  rw [apolarAct_mul, apolarAct_linU_formF3, apolarAct_sum_right]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [show MvPolynomial.C (2 * ζ s) * linForm (L s.1) * MvPolynomial.X (Sum.inr s) =
      (2 * ζ s) • (linForm (L s.1) * MvPolynomial.X (Sum.inr s)) by
      rw [MvPolynomial.smul_eq_C_mul, mul_assoc], apolarAct_smul_right]
  suffices h0 : apolarAct (linU ξ * linU η) (linForm (L s.1) * MvPolynomial.X (Sum.inr s)) = 0 by
    rw [h0, smul_zero]
  unfold linU
  rw [Finset.sum_mul, apolarAct_sum_left]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [Finset.mul_sum, apolarAct_sum_left]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [show MvPolynomial.C (ξ p) * MvPolynomial.X (Sum.inr p) *
        (MvPolynomial.C (η q) * MvPolynomial.X (Sum.inr q)) =
      (ξ p * η q) • (MvPolynomial.X (Sum.inr p) * MvPolynomial.X (Sum.inr q)) by
      rw [MvPolynomial.smul_eq_C_mul, map_mul]; ring,
    apolarAct_smul_left, apolarAct_X_inr_X_inr_linForm_X_inr, smul_zero]

lemma apolarAct_X_inr_linU_formF3_eq_zero {k m : ℕ} (L : Fin k → Fin 2 → K)
    (p₀ : Fin k × Fin m) (ξ η : Fin k × Fin m → K) :
    apolarAct (MvPolynomial.X (Sum.inr p₀) * linU η) (apolarAct (linU ξ) (formF (m := m) 3 L)) = 0 := by
  have h1 : MvPolynomial.X (Sum.inr p₀) = linU (Pi.single p₀ (1 : K)) := (linU_single p₀).symm
  rw [h1, ← apolarAct_mul]
  exact apolarAct_linU_linU_linU_formF3 L (Pi.single p₀ 1) η ξ

lemma hessianUMatrix_isSymm {k m : ℕ} (G : MvPolynomial (VarIdx k m) K) (x : Fin 2 → K) :
    (hessianUMatrix G x).IsSymm := by
  ext p q
  simp only [Matrix.transpose_apply, hessianUMatrix, Matrix.of_apply]
  congr 2
  ring

lemma hessianUMatrix_mulVec_dotProduct {k m : ℕ} (G : MvPolynomial (VarIdx k m) K)
    (x : Fin 2 → K) (ξ η : Fin k × Fin m → K) :
    dotProduct ξ ((hessianUMatrix G x).mulVec η) =
      MvPolynomial.constantCoeff (apolarAct (linP x * linU ξ * linU η) G) := by
  simp only [dotProduct, Matrix.mulVec, hessianUMatrix, Matrix.of_apply, Finset.mul_sum]
  have hprod : linP x * linU ξ * linU η =
      ∑ p : Fin k × Fin m, ∑ q : Fin k × Fin m,
        (ξ p * η q) • (linP x * MvPolynomial.X (Sum.inr p) * MvPolynomial.X (Sum.inr q)) := by
    unfold linU
    rw [Finset.mul_sum (s := Finset.univ) (a := linP x), Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [MvPolynomial.smul_eq_C_mul, map_mul]
    ring
  rw [hprod, apolarAct_sum_left, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [apolarAct_sum_left, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [apolarAct_smul_left, MvPolynomial.constantCoeff_smul, smul_eq_mul]
  unfold linP
  ring

lemma hessianUMatrix_formF3 {k m : ℕ} (L : Fin k → Fin 2 → K) (x : Fin 2 → K) :
    hessianUMatrix (formF (m := m) 3 L) x =
      Matrix.diagonal (fun p : Fin k × Fin m => 2 * (x 0 * L p.1 0 + x 1 * L p.1 1)) := by
  ext p q
  simp only [hessianUMatrix, Matrix.of_apply, Matrix.diagonal_apply]
  rw [show (MvPolynomial.C (x 0) * MvPolynomial.X (Sum.inl 0) +
      MvPolynomial.C (x 1) * MvPolynomial.X (Sum.inl 1)) = linP x from rfl]
  rw [mul_assoc, mul_comm (MvPolynomial.X (Sum.inr p)), ← mul_assoc, apolarAct_mul,
    apolarAct_X_inr_formF3]
  rw [apolarAct_mul, apolarAct_X_mul]
  rw [show MvPolynomial.C (2 : K) * linForm (L p.1) = (2 : K) • linForm (L p.1) by
      rw [MvPolynomial.smul_eq_C_mul],
    apolarAct_smul_right, apolarAct_X_inr_linForm, smul_zero, zero_mul, zero_add, apolarAct_X_X]
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte, mul_one, apolarAct_smul_right]
    have hlin : apolarAct (linP (k := k) (m := m) x) (linForm (L p.1)) =
        MvPolynomial.C (x 0 * L p.1 0 + x 1 * L p.1 1) := by
      simpa [linP] using apolarAct_linP_linForm (k := k) (m := m) x (L p.1)
    rw [hlin, MvPolynomial.constantCoeff_smul, MvPolynomial.constantCoeff_C, smul_eq_mul]
  · have hne : (Sum.inr q : VarIdx k m) ≠ Sum.inr p := fun h => hpq (Sum.inr.inj h).symm
    simp only [hpq, hne, ↓reduceIte, mul_zero, apolarAct_zero_right, map_zero]

lemma constantCoeff_apolarAct_linP_linU_linU_formF3 {k m : ℕ}
    (L : Fin k → Fin 2 → K) (x : Fin 2 → K) (ξ η : Fin k × Fin m → K) :
    MvPolynomial.constantCoeff (apolarAct (linP x * linU ξ * linU η) (formF (m := m) 3 L)) =
      ∑ p : Fin k × Fin m, 2 * (x 0 * L p.1 0 + x 1 * L p.1 1) * (ξ p * η p) := by
  rw [← hessianUMatrix_mulVec_dotProduct, hessianUMatrix_formF3]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun p _ => by ring

lemma hessianUMatrix_add {k m : ℕ} (G₁ G₂ : MvPolynomial (VarIdx k m) K) (x : Fin 2 → K) :
    hessianUMatrix (G₁ + G₂) x = hessianUMatrix G₁ x + hessianUMatrix G₂ x := by
  ext p q
  simp [hessianUMatrix, apolarAct_add_right]

lemma hessianUMatrix_sum {k m : ℕ} {α : Type*} (s : Finset α)
    (G : α → MvPolynomial (VarIdx k m) K) (x : Fin 2 → K) :
    hessianUMatrix (∑ a ∈ s, G a) x = ∑ a ∈ s, hessianUMatrix (G a) x := by
  ext p q
  simp [hessianUMatrix, Matrix.sum_apply, apolarAct_sum_right]

lemma exists_generic_linP [CharZero K] {k : ℕ} {L : Fin k → Fin 2 → K} (hL : PairwiseNonProp L) :
    ∃ x : Fin 2 → K, ∀ r : Fin k, x 0 * L r 0 + x 1 * L r 1 ≠ 0 := by
  classical
  let W : Fin k → Submodule K (Fin 2 → K) := fun r =>
    { carrier := {x | x 0 * L r 0 + x 1 * L r 1 = 0}
      add_mem' := fun {x y} hx hy => by
        change (x 0 + y 0) * L r 0 + (x 1 + y 1) * L r 1 = 0
        have : (x 0 + y 0) * L r 0 + (x 1 + y 1) * L r 1 =
            (x 0 * L r 0 + x 1 * L r 1) + (y 0 * L r 0 + y 1 * L r 1) := by ring
        rw [this, hx, hy, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c {x} hx => by
        change (c * x 0) * L r 0 + (c * x 1) * L r 1 = 0
        have : (c * x 0) * L r 0 + (c * x 1) * L r 1 = c * (x 0 * L r 0 + x 1 * L r 1) := by ring
        rw [this, hx, mul_zero] }
  have hproper : ∀ U ∈ (Finset.univ.image W), U ≠ ⊤ := by
    intro U hU htop
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hU
    apply hL.1 r
    funext i
    fin_cases i
    · have hmem : (![1, 0] : Fin 2 → K) ∈ W r := htop ▸ Submodule.mem_top
      simpa [W] using hmem
    · have hmem : (![0, 1] : Fin 2 → K) ∈ W r := htop ▸ Submodule.mem_top
      simpa [W] using hmem
  obtain ⟨x, hx⟩ := exists_notMem_biUnion_proper_subspaces (Finset.univ.image W) hproper
  refine ⟨x, fun r h0 => hx (W r) (Finset.mem_image_of_mem W (Finset.mem_univ r)) h0⟩

/-! ### 3. `essentialSpace` and `compUImage` characterization -/

lemma essentialSpace_le_homog1 {ι : Type v} [Fintype ι] [DecidableEq ι]
    {F : MvPolynomial ι K} (hF : F.IsHomogeneous 3) :
    essentialSpace F ≤ MvPolynomial.homogeneousSubmodule ι K 1 := by
  rw [essentialSpace, Submodule.span_le]
  rintro g ⟨h, hh, rfl⟩
  rw [MvPolynomial.mem_homogeneousSubmodule] at hh
  change (apolarAct h F).IsHomogeneous 1
  exact apolarAct_isHomogeneous hh hF

lemma apolarAct_linear_eq_zero_iff_essentialSpace {ι : Type v} [Fintype ι] [DecidableEq ι]
    [CharZero K] {F : MvPolynomial ι K} (hF : F.IsHomogeneous 3)
    {h : MvPolynomial ι K} (hh : h.IsHomogeneous 1) :
    apolarAct h F = 0 ↔ ∀ g ∈ essentialSpace F, apolarAct h g = 0 := by
  constructor
  · intro h0 g hg
    refine Submodule.span_induction (p := fun g _ => apolarAct h g = 0)
      (fun g hgmem => by
        rcases hgmem with ⟨p, _, rfl⟩
        rw [← apolarAct_mul, mul_comm, apolarAct_mul, h0, apolarAct_zero_right])
      (apolarAct_zero_right h)
      (fun x y _ _ hx hy => by rw [apolarAct_add_right, hx, hy, add_zero])
      (fun c x _ hx => by rw [apolarAct_smul_right, hx, smul_zero])
      hg
  · intro hall
    have hdeg2 : (apolarAct h F).IsHomogeneous 2 := apolarAct_isHomogeneous hh hF
    apply apolarAct_eq_zero_of_all_deg_eq_zero hdeg2
    intro p hp
    rw [← apolarAct_mul, mul_comm, apolarAct_mul]
    exact hall (apolarAct p F) (Submodule.subset_span ⟨p, (MvPolynomial.mem_homogeneousSubmodule 2 p).mpr hp, rfl⟩)

lemma apolarAct_linU_eq_zero_iff_compUImage [CharZero K] {k m : ℕ}
    {F : MvPolynomial (VarIdx k m) K} (hF : F.IsHomogeneous 3) (ξ : Fin k × Fin m → K) :
    apolarAct (linU ξ) F = 0 ↔ ∀ u ∈ compUImage F, dotProduct ξ u = 0 := by
  rw [apolarAct_linear_eq_zero_iff_essentialSpace hF (linU_isHomogeneous ξ)]
  constructor
  · rintro hall _ ⟨g, hg, rfl⟩
    have hg1 : g.IsHomogeneous 1 :=
      (MvPolynomial.mem_homogeneousSubmodule 1 g).mp (essentialSpace_le_homog1 hF hg)
    have h0 := hall g hg
    rw [apolarAct_linU_of_isHomogeneous_one ξ hg1] at h0
    exact MvPolynomial.C_eq_zero.mp h0
  · intro hall g hg
    have hg1 : g.IsHomogeneous 1 :=
      (MvPolynomial.mem_homogeneousSubmodule 1 g).mp (essentialSpace_le_homog1 hF hg)
    rw [apolarAct_linU_of_isHomogeneous_one ξ hg1,
      hall (projU g) (Submodule.mem_map_of_mem hg), map_zero]

lemma mem_privateAnn_iff {k m : ℕ} {L : Fin k → Fin 2 → K} (D : CubicDecomp K m L)
    (q : D.idx) (ξ : Fin k × Fin m → K) :
    ξ ∈ privateAnn D q ↔
      ∀ q' : D.idx, q' ≠ q → ∀ u ∈ compUImage (D.Fcomp q'), dotProduct ξ u = 0 := by
  unfold privateAnn
  simp only [LinearMap.mem_ker, LinearMap.pi_apply, funext_iff, Pi.zero_apply,
    Fintype.linearCombination_apply, Subtype.forall]
  constructor
  · intro h q' hne u hu
    simpa [dotProduct, smul_eq_mul] using h q' hne u hu
  · intro h q' hne u hu
    simpa [dotProduct, smul_eq_mul] using h q' hne u hu

lemma privateAnn_eq_orthSub {k m : ℕ} {L : Fin k → Fin 2 → K} (D : CubicDecomp K m L) (q : D.idx) :
    privateAnn D q = orthSub (⨆ (q' : D.idx) (_ : q' ≠ q), compUImage (D.Fcomp q')) := by
  ext ξ
  rw [mem_privateAnn_iff, mem_orthSub]
  constructor
  · intro h u hu
    refine Submodule.iSup_induction' (p := fun q' => ⨆ (_ : q' ≠ q), compUImage (D.Fcomp q'))
      (motive := fun u _ => dotProduct ξ u = 0)
      (fun q' z hz => by
        refine Submodule.iSup_induction' (p := fun (_ : q' ≠ q) => compUImage (D.Fcomp q'))
          (motive := fun z _ => dotProduct ξ z = 0)
          (fun hne w hw => h q' hne w hw)
          (by simp)
          (fun x y _ _ hx hy => by rw [dotProduct_add, hx, hy, add_zero])
          hz)
      (by simp)
      (fun x y _ _ hx hy => by rw [dotProduct_add, hx, hy, add_zero])
      hu
  · intro h q' hne u hu
    exact h u (Submodule.mem_iSup_of_mem q' (Submodule.mem_iSup_of_mem hne hu))

/-! ### 4. Proof of Lemma 3.1 (`lem_3_1_budget_impl`) -/

/-- Subspace `E_q + K · ℓ_q` viewed inside `R₁` has dimension `≤ HF_{W_q}(1) ≤ len(W_q)`. -/
lemma finrank_essentialSpace_sup_pt_le [CharZero K] {k m : ℕ} {L : Fin k → Fin 2 → K}
    (D : CubicDecomp K m L) (q : D.idx) :
    Module.finrank K ↥(essentialSpace (D.Fcomp q) ⊔ Submodule.span K {linVec (D.pt q)}) ≤
      schemeLen (D.comp q) := by
  let V₁ := MvPolynomial.homogeneousSubmodule (VarIdx k m) K 1
  have hF3 : (D.Fcomp q).IsHomogeneous 3 :=
    (MvPolynomial.mem_homogeneousSubmodule 3 _).mp (D.Fcomp_homog q)
  have hleV1 : essentialSpace (D.Fcomp q) ⊔ Submodule.span K {linVec (D.pt q)} ≤ V₁ := by
    apply sup_le (essentialSpace_le_homog1 hF3)
    rw [Submodule.span_singleton_le_iff_mem, MvPolynomial.mem_homogeneousSubmodule]
    exact linVec_isHomogeneous (D.pt q)
  let Esub : Submodule K V₁ :=
    (essentialSpace (D.Fcomp q) ⊔ Submodule.span K {linVec (D.pt q)}).comap V₁.subtype
  have hEsub_fin : Module.finrank K Esub =
      Module.finrank K ↥(essentialSpace (D.Fcomp q) ⊔ Submodule.span K {linVec (D.pt q)}) := by
    have e : Esub ≃ₗ[K] ↥(essentialSpace (D.Fcomp q) ⊔ Submodule.span K {linVec (D.pt q)}) :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨⟨y.1, hleV1 y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  rw [← hEsub_fin]
  -- Under `apolarPair K (VarIdx k m) 1`, every `h ∈ idealDeg (D.comp q) 1` annihilates `Esub`!
  let Ψ : V₁ →ₗ[K] (Esub →ₗ[K] K) :=
    { toFun := fun h =>
        { toFun := fun x => apolarPair K (VarIdx k m) 1 h x.1
          map_add' := fun x1 x2 => by simp
          map_smul' := fun c x => by simp }
      map_add' := fun h1 h2 => by ext x; simp
      map_smul' := fun c h => by ext x; simp }
  have hI_le_ker : idealDeg (D.comp q) 1 ≤ LinearMap.ker Ψ := by
    intro h hh
    rw [LinearMap.mem_ker]
    ext ⟨x, hx⟩
    change apolarPair K (VarIdx k m) 1 h x = 0
    rw [apolarPair_apply]
    have hh1 : h.1.IsHomogeneous 1 := (MvPolynomial.mem_homogeneousSubmodule 1 h.1).mp h.2
    have hmemI : h.1 ∈ D.comp q := hh
    obtain ⟨g, hg, v, hv, hgv⟩ := Submodule.mem_sup.mp hx
    change MvPolynomial.constantCoeff (apolarAct h.1 (V₁.subtype x)) = 0
    rw [← hgv, apolarAct_add_right, map_add]
    have hg0 : apolarAct h.1 g = 0 := by
      have hact0 : apolarAct h.1 (D.Fcomp q) = 0 := by
        have hdeg2 : (apolarAct h.1 (D.Fcomp q)).IsHomogeneous 2 :=
          apolarAct_isHomogeneous hh1 hF3
        apply apolarAct_eq_zero_of_all_deg_eq_zero hdeg2
        intro p _
        rw [← apolarAct_mul]
        exact D.Fcomp_apolar q (p * h.1) ((D.comp q).mul_mem_left p hmemI)
      exact (apolarAct_linear_eq_zero_iff_essentialSpace hF3 hh1).mp hact0 g hg
    have hv0 : apolarAct h.1 v = 0 := by
      rw [Submodule.mem_span_singleton] at hv
      obtain ⟨c, rfl⟩ := hv
      rw [apolarAct_smul_right, apolarAct_linear_linVec hh1 (D.pt q)]
      have hsupp : InSupport (D.comp q) (D.pt q) :=
        ((D.comp_local q).2 (D.pt q)).mpr ⟨1, one_ne_zero, by simp⟩
      rw [hsupp.2 h.1 hmemI, map_zero, smul_zero]
    rw [hg0, hv0, map_zero, add_zero]
  -- `Ψ` is surjective because `apolarPair K _ 1` is nondegenerate!
  have hsurj : Function.Surjective Ψ := by
    let Ψfull : V₁ →ₗ[K] Module.Dual K V₁ := apolarPair K (VarIdx k m) 1
    have hinj : Function.Injective Ψfull := by
      rw [injective_iff_map_eq_zero]
      intro h hh
      apply apolarPair_nondegenerate_right h
      intro x
      rw [apolarPair_symm]
      exact LinearMap.congr_fun hh x
    have hfin : Module.finrank K (Module.Dual K V₁) = Module.finrank K V₁ := by
      have e := (Module.finBasis K V₁).dualBasis.equivFun
      simp [e.finrank_eq]
    have hfull_surj : Function.Surjective Ψfull :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin.symm).mp hinj
    intro f
    obtain ⟨U, hU⟩ := Submodule.exists_isCompl Esub
    let g' : Module.Dual K V₁ := f.comp (Submodule.projectionOnto Esub U hU)
    obtain ⟨h, hh⟩ := hfull_surj g'
    refine ⟨h, ?_⟩
    ext ⟨x, hx⟩
    have h1 : apolarPair K (VarIdx k m) 1 h x = g' x := LinearMap.congr_fun hh x
    change apolarPair K (VarIdx k m) 1 h x = f ⟨x, hx⟩
    rw [h1]
    simp [g', Submodule.projectionOnto_apply_left hU ⟨x, hx⟩]
  -- `finrank Esub = finrank (range Ψ) = finrank V₁ - finrank (ker Ψ) ≤ finrank V₁ - finrank (idealDeg) = hilbertFn 1 ≤ schemeLen`
  have hrn := LinearMap.finrank_range_add_finrank_ker Ψ
  have hEdual : Module.finrank K (Esub →ₗ[K] K) = Module.finrank K Esub := by
    convert Subspace.dual_finrank_eq (K := K) (V := Esub)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hEdual] at hrn
  have hquot : Module.finrank K (V₁ ⧸ idealDeg (D.comp q) 1) +
      Module.finrank K (idealDeg (D.comp q) 1) = Module.finrank K V₁ :=
    Submodule.finrank_quotient_add_finrank (idealDeg (D.comp q) 1)
  have hle_ker : Module.finrank K (idealDeg (D.comp q) 1) ≤ Module.finrank K (LinearMap.ker Ψ) :=
    Submodule.finrank_mono hI_le_ker
  have hhf_le : hilbertFn (D.comp q) 1 ≤ schemeLen (D.comp q) :=
    hilbertFn_le_schemeLen (D.comp_local q).1 1
  change Module.finrank K (V₁ ⧸ idealDeg (D.comp q) 1) ≤ schemeLen (D.comp q) at hhf_le
  omega

theorem lem_3_1_budget_impl [CharZero K] [IsAlgClosed K]
    {k m : ℕ} (_hk : 2 ≤ k) (_hm : 1 ≤ m)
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
        apolarAct (linU ξ) (D.Fcomp q) = apolarAct (linU ξ) (formF (m := m) 3 L)) := by
  have hpart1 : ∀ q : D.idx, compUDim (D.Fcomp q) ≤ schemeLen (D.comp q) := by
    intro q
    have hF3 : (D.Fcomp q).IsHomogeneous 3 :=
      (MvPolynomial.mem_homogeneousSubmodule 3 _).mp (D.Fcomp_homog q)
    have _ : FiniteDimensional K (essentialSpace (D.Fcomp q)) :=
      FiniteDimensional.of_injective (Submodule.inclusion (essentialSpace_le_homog1 hF3))
        (Submodule.inclusion_injective _)
    have _ : FiniteDimensional K ↥(essentialSpace (D.Fcomp q) ⊔ Submodule.span K {linVec (D.pt q)}) := by
      have hle : essentialSpace (D.Fcomp q) ⊔ Submodule.span K {linVec (D.pt q)} ≤
          MvPolynomial.homogeneousSubmodule (VarIdx k m) K 1 := by
        apply sup_le (essentialSpace_le_homog1 hF3)
        rw [Submodule.span_singleton_le_iff_mem, MvPolynomial.mem_homogeneousSubmodule]
        exact linVec_isHomogeneous (D.pt q)
      exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
    have h1 : compUDim (D.Fcomp q) ≤ Module.finrank K (essentialSpace (D.Fcomp q)) := by
      unfold compUDim compUImage
      exact Submodule.finrank_map_le projU (essentialSpace (D.Fcomp q))
    have h2 : Module.finrank K (essentialSpace (D.Fcomp q)) ≤
        Module.finrank K ↥(essentialSpace (D.Fcomp q) ⊔ Submodule.span K {linVec (D.pt q)}) :=
      Submodule.finrank_mono le_sup_left
    exact le_trans (le_trans h1 h2) (finrank_essentialSpace_sup_pt_le D q)
  have hpart2 : ∀ q : D.idx, OnLine (D.pt q) → 1 ≤ compSurplus (D.comp q) (D.Fcomp q) := by
    intro q hon
    let E := essentialSpace (D.Fcomp q) ⊔ Submodule.span K {linVec (D.pt q)}
    have hF3 : (D.Fcomp q).IsHomogeneous 3 :=
      (MvPolynomial.mem_homogeneousSubmodule 3 _).mp (D.Fcomp_homog q)
    have hEfin : FiniteDimensional K E := by
      have hle : E ≤ MvPolynomial.homogeneousSubmodule (VarIdx k m) K 1 := by
        apply sup_le (essentialSpace_le_homog1 hF3)
        rw [Submodule.span_singleton_le_iff_mem, MvPolynomial.mem_homogeneousSubmodule]
        exact linVec_isHomogeneous (D.pt q)
      exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
    let f : E →ₗ[K] (Fin k × Fin m → K) := projU.comp E.subtype
    have hproj_pt : projU (linVec (D.pt q)) = 0 := by
      ext p
      simp only [projU, linVec, LinearMap.pi_apply, MvPolynomial.lcoeff_apply, map_sum,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, Pi.zero_apply]
      rw [Finset.sum_eq_single (Sum.inr p)]
      · simp [hon p]
      · intro a _ ha
        simp [Finsupp.single_eq_single_iff, ha]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hrange : LinearMap.range f = compUImage (D.Fcomp q) := by
      ext u
      constructor
      · rintro ⟨⟨w, hw⟩, rfl⟩
        obtain ⟨g, hg, v, hv, rfl⟩ := Submodule.mem_sup.mp hw
        rw [Submodule.mem_span_singleton] at hv
        obtain ⟨c, rfl⟩ := hv
        change projU (g + c • linVec (D.pt q)) ∈ compUImage (D.Fcomp q)
        rw [map_add, map_smul, hproj_pt, smul_zero, add_zero]
        exact Submodule.mem_map_of_mem hg
      · rintro ⟨g, hg, rfl⟩
        exact ⟨⟨g, Submodule.mem_sup_left hg⟩, rfl⟩
    have hpt_ne : (⟨linVec (D.pt q), Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)⟩ : E) ≠ 0 := by
      intro h0
      have hval : linVec (D.pt q) = 0 := congrArg Subtype.val h0
      apply D.pt_nonprop.1 q
      funext a
      have hcoeff := congrArg (fun p => p.coeff (Finsupp.single a 1)) hval
      simp only [linVec, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        AddMonoidAlgebra.coeff_zero] at hcoeff
      rw [Finset.sum_eq_single a] at hcoeff
      · simpa using hcoeff
      · intro b _ hba; simp [Finsupp.single_eq_single_iff, hba]
      · intro h; exact (h (Finset.mem_univ a)).elim
    have hker_pos : 1 ≤ Module.finrank K (LinearMap.ker f) := by
      have hmem : (⟨linVec (D.pt q), Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)⟩ : E) ∈
          LinearMap.ker f := by
        change projU (linVec (D.pt q)) = 0
        exact hproj_pt
      have hbot : LinearMap.ker f ≠ ⊥ := fun hbot => hpt_ne (by rw [hbot] at hmem; exact hmem)
      exact Nat.pos_of_ne_zero (fun h0 => hbot (Submodule.finrank_eq_zero.mp h0))
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange] at hrn
    have hE_le : Module.finrank K E ≤ schemeLen (D.comp q) := finrank_essentialSpace_sup_pt_le D q
    unfold compSurplus compUDim
    omega
  have hpart3 : (⨆ q : D.idx, compUImage (D.Fcomp q)) = ⊤ := by
    apply eq_top_of_orthSub_eq_bot
    rw [Submodule.eq_bot_iff]
    intro ξ hξ
    have hact_each : ∀ q : D.idx, apolarAct (linU ξ) (D.Fcomp q) = 0 := fun q => by
      rw [apolarAct_linU_eq_zero_iff_compUImage ((MvPolynomial.mem_homogeneousSubmodule 3 _).mp (D.Fcomp_homog q))]
      intro u hu
      exact hξ u (Submodule.mem_iSup_of_mem q hu)
    have hact_F : apolarAct (linU ξ) (formF (m := m) 3 L) = 0 := by
      rw [← D.Fcomp_sum, apolarAct_sum_right]
      exact Finset.sum_eq_zero fun q _ => hact_each q
    obtain ⟨x, hx⟩ := exists_generic_linP hL
    funext p
    have hhess := constantCoeff_apolarAct_linP_linU_linU_formF3 L x ξ (Pi.single p 1)
    have h0 : MvPolynomial.constantCoeff
        (apolarAct (linP x * linU ξ * linU (Pi.single p 1)) (formF (m := m) 3 L)) = 0 := by
      rw [show linP x * linU ξ * linU (Pi.single p 1) = (linP x * linU (Pi.single p 1)) * linU ξ by ring,
        apolarAct_mul, hact_F, apolarAct_zero_right, map_zero]
    rw [h0] at hhess
    symm at hhess
    rw [Finset.sum_eq_single p] at hhess
    · simp only [Pi.single_eq_same, mul_one] at hhess
      have h2ne : (2 : K) ≠ 0 := two_ne_zero
      have hcoeff_ne : 2 * (x 0 * L p.1 0 + x 1 * L p.1 1) ≠ 0 := mul_ne_zero h2ne (hx p.1)
      exact (mul_eq_zero.mp hhess).resolve_left hcoeff_ne
    · intro q _ hqp; simp [Pi.single_eq_of_ne hqp]
    · intro hp; exact (hp (Finset.mem_univ p)).elim
  have hsum_ge_km : k * m ≤ ∑ q : D.idx, compUDim (D.Fcomp q) := by
    have h1 := finrank_iSup_le_sum (fun q : D.idx => compUImage (D.Fcomp q))
    rw [hpart3, finrank_top, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
    exact h1
  have hsum_surp : decompDbig D + ∑ q : D.idx, compUDim (D.Fcomp q) = ∑ q : D.idx, schemeLen (D.comp q) := by
    unfold decompDbig compSurplus
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => Nat.sub_add_cancel (hpart1 q)
  have hpart4 : decompDbig D + decompOmega D + k * m = ∑ q : D.idx, schemeLen (D.comp q) := by
    unfold decompOmega
    omega
  have hpart5 : decompDbig D + decompOmega D ≤ 2 * k := by
    have htot := D.total_len_le
    have hkm : k * (m + 2) = k * m + 2 * k := by ring
    omega
  have hpart6 : ∀ q : D.idx,
      compUDim (D.Fcomp q) - decompOmega D ≤ Module.finrank K (privateAnn D q) ∧
      ∀ ξ ∈ privateAnn D q,
        apolarAct (linU ξ) (D.Fcomp q) = apolarAct (linU ξ) (formF (m := m) 3 L) := by
    intro q
    constructor
    · rw [privateAnn_eq_orthSub]
      let Wother := ⨆ (q' : D.idx) (_ : q' ≠ q), compUImage (D.Fcomp q')
      have horth := finrank_orthSub_add Wother
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at horth
      have hWother_eq : Wother = ⨆ q' : {x : D.idx // x ≠ q}, compUImage (D.Fcomp q'.1) := by
        simp [Wother, iSup_subtype]
      have hWother_le : Module.finrank K Wother ≤
          ∑ q' ∈ Finset.univ.erase q, compUDim (D.Fcomp q') := by
        rw [hWother_eq]
        have hle := finrank_iSup_le_sum (fun q' : {x : D.idx // x ≠ q} => compUImage (D.Fcomp q'.1))
        have hsub : ∑ q' ∈ Finset.univ.erase q, compUDim (D.Fcomp q') =
            ∑ q' : {x : D.idx // x ≠ q}, compUDim (D.Fcomp q'.1) :=
          Finset.sum_subtype (Finset.univ.erase q) (fun _ => by simp) (fun q' => compUDim (D.Fcomp q'))
        rw [hsub]
        exact hle
      have hsplit : compUDim (D.Fcomp q) + ∑ q' ∈ Finset.univ.erase q, compUDim (D.Fcomp q') =
          ∑ q' : D.idx, compUDim (D.Fcomp q') :=
        Finset.add_sum_erase Finset.univ (fun q' => compUDim (D.Fcomp q')) (Finset.mem_univ q)
      change Module.finrank K (orthSub Wother) ≥ compUDim (D.Fcomp q) - decompOmega D
      unfold decompOmega
      omega
    · intro ξ hξ
      rw [mem_privateAnn_iff] at hξ
      rw [← D.Fcomp_sum, apolarAct_sum_right]
      symm
      refine Finset.sum_eq_single q (fun q' _ hne => ?_) (fun h => (h (Finset.mem_univ q)).elim)
      rw [apolarAct_linU_eq_zero_iff_compUImage ((MvPolynomial.mem_homogeneousSubmodule 3 _).mp (D.Fcomp_homog q'))]
      exact hξ q' hne
  exact ⟨hpart1, hpart2, hpart3, hpart4, hpart5, hpart6⟩

/-! ### 5. Proof of Lemma 3.2(3) (`lem_3_2_socle_bounds_impl`) -/

lemma rank_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (M : Matrix α α K) :
    (M.submatrix e.symm e.symm).rank = M.rank := by
  let eFun : (α → K) ≃ₗ[K] (β → K) := LinearEquiv.funCongrLeft K K e.symm
  have hcomp : (M.submatrix e.symm e.symm).mulVecLin =
      eFun.toLinearMap.comp (M.mulVecLin.comp eFun.symm.toLinearMap) := by
    ext v b
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eFun, LinearEquiv.funCongrLeft_apply,
      LinearEquiv.funCongrLeft_symm]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp
  rw [Matrix.rank, Matrix.rank, hcomp, LinearMap.range_comp, LinearMap.range_comp,
    LinearEquiv.range, Submodule.map_top]
  exact LinearEquiv.finrank_map_eq eFun (LinearMap.range M.mulVecLin)

theorem lem_3_2_socle_bounds_impl [CharZero K] [IsAlgClosed K]
    {k m : ℕ} (_hk : 2 ≤ k) (_hm : 1 ≤ m)
    {L : Fin k → Fin 2 → K} (_hL : PairwiseNonProp L)
    (D : CubicDecomp K m L) (q : D.idx) (x : Fin 2 → K) :
    (OnLine (D.pt q) → (∃ x' : Fin 2 → K, hessianUMatrix (D.Fcomp q) x' ≠ 0) →
      2 ≤ schemeLen (D.comp q) ∧
      (hessianUMatrix (D.Fcomp q) x).rank ≤ schemeLen (D.comp q) - 2) ∧
    (¬ OnLine (D.pt q) →
      (hessianUMatrix (D.Fcomp q) x).rank ≤ schemeLen (D.comp q)) := by
  have hpos : 1 ≤ schemeLen (D.comp q) := (schemeLen_pos (D.comp_local q).1).1
  have hF3 : (D.Fcomp q).IsHomogeneous 3 :=
    (MvPolynomial.mem_homogeneousSubmodule 3 _).mp (D.Fcomp_homog q)
  have hrank_factor_sub : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (S : Submodule K (Fin n → K))
      {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (T : S →ₗ[K] V) (B : V →ₗ[K] (V →ₗ[K] K)),
      (∀ ξ η : S, M.toBilin' ξ.1 η.1 = B (T ξ) (T η)) →
      Module.finrank K (LinearMap.range (M.toBilin'.restrict S)) ≤
        Module.finrank K (LinearMap.range B) := by
    intro n M S V _ _ _ T B hfac
    have hcomp : M.toBilin'.restrict S = (T.dualMap.comp B).comp T := by
      ext ξ η
      exact hfac ξ η
    rw [hcomp]
    have h1 : LinearMap.range ((T.dualMap.comp B).comp T) ≤ LinearMap.range (T.dualMap.comp B) :=
      LinearMap.range_comp_le_range T (T.dualMap.comp B)
    have h2 : Module.finrank K (LinearMap.range (T.dualMap.comp B)) ≤
        Module.finrank K (LinearMap.range B) := by
      rw [LinearMap.range_comp]
      exact Submodule.finrank_map_le T.dualMap (LinearMap.range B)
    exact le_trans (Submodule.finrank_mono h1) h2
  constructor
  · intro hon ⟨x', hx'ne⟩
    -- Pick `y₀ ∈ P*` with `eval (D.pt q) y₀ = 1`.
    have hex_a : ∃ a : Fin 2, D.pt q (Sum.inl a) ≠ 0 := by
      by_contra hno
      apply D.pt_nonprop.1 q
      funext idx
      cases idx with
      | inl a => by_contra h; exact hno ⟨a, h⟩
      | inr p => exact hon p
    obtain ⟨a₀, ha₀⟩ := hex_a
    let y₀ : MvPolynomial (VarIdx k m) K :=
      MvPolynomial.C (D.pt q (Sum.inl a₀))⁻¹ * MvPolynomial.X (Sum.inl a₀)
    have hy₀_hom : y₀.IsHomogeneous 1 := by
      simpa using (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X _ _)
    have hy₀_ev : MvPolynomial.eval (D.pt q) y₀ = 1 := by
      simp [y₀, inv_mul_cancel₀ ha₀]
    have hnzd := localScheme_nzd (D.comp_local q) hy₀_hom hy₀_ev
    obtain ⟨hlocA, hfinA, hmA_iff, hmA_fin, hnilp⟩ := localScheme_isLocalRing (D.comp_local q) hy₀_hom hy₀_ev
    let J := D.comp q ⊔ Ideal.span ({y₀ - 1} : Set (MvPolynomial (VarIdx k m) K))
    let A := MvPolynomial (VarIdx k m) K ⧸ J
    let _ := hlocA
    have _ : FiniteDimensional K A := Module.finite_of_finrank_pos (hfinA.symm ▸ hpos)
    let mA : Submodule K A := (IsLocalRing.maximalIdeal A).restrictScalars K
    have hmA_fin' : Module.finrank K mA + 1 = schemeLen (D.comp q) := hmA_fin
    have hlen2 : 2 ≤ schemeLen (D.comp q) := by
      by_contra hlt
      have hlen1 : schemeLen (D.comp q) = 1 := by omega
      have hmA_zero : Module.finrank K mA = 0 := by omega
      have hmA_bot : mA = ⊥ := Submodule.finrank_eq_zero.mp hmA_zero
      apply hx'ne
      ext p₁ p₂
      simp only [hessianUMatrix, Matrix.of_apply, Matrix.zero_apply]
      have hXp1_mA : Ideal.Quotient.mk J (MvPolynomial.X (Sum.inr p₁)) ∈ mA :=
        (hmA_iff _).mpr (by simp [hon p₁])
      have hXp1_0 : Ideal.Quotient.mk J (MvPolynomial.X (Sum.inr p₁)) = 0 := by
        have : Ideal.Quotient.mk J (MvPolynomial.X (Sum.inr p₁)) ∈ (⊥ : Submodule K A) :=
          hmA_bot ▸ hXp1_mA
        exact this
      have hXp1_I : MvPolynomial.X (Sum.inr p₁) ∈ D.comp q :=
        mem_ideal_of_mem_sup_span_sub_one (D.comp_local q).1.1 hy₀_hom hnzd
          (MvPolynomial.isHomogeneous_X K _) (Ideal.Quotient.eq_zero_iff_mem.mp hXp1_0)
      have hmul_I : (MvPolynomial.C (x' 0) * MvPolynomial.X (Sum.inl 0) +
          MvPolynomial.C (x' 1) * MvPolynomial.X (Sum.inl 1)) *
          MvPolynomial.X (Sum.inr p₁) * MvPolynomial.X (Sum.inr p₂) ∈ D.comp q :=
        (D.comp q).mul_mem_right _ ((D.comp q).mul_mem_left _ hXp1_I)
      rw [D.Fcomp_apolar q _ hmul_I, map_zero]
    refine ⟨hlen2, ?_⟩
    have hmA_ne : IsLocalRing.maximalIdeal A ≠ ⊥ := by
      intro hbot
      have h0 : Module.finrank K mA = 0 := by
        change Module.finrank K ((IsLocalRing.maximalIdeal A).restrictScalars K) = 0
        rw [hbot]; exact finrank_bot K A
      omega
    obtain ⟨s, hs_mA, hs_ne, hs_soc⟩ := exists_nonzero_socle_of_isLocalRing hnilp hmA_ne
    obtain ⟨Λ, hΛ⟩ := exists_local_duality_functional (D.comp_local q).1 hy₀_hom hnzd hF3 (D.Fcomp_apolar q)
    let B : mA →ₗ[K] (mA →ₗ[K] K) :=
      { toFun := fun a =>
          { toFun := fun b => Λ (Ideal.Quotient.mk J (linP x) * a.1 * b.1)
            map_add' := fun b1 b2 => by simp [mul_add]
            map_smul' := fun c b => by
              change Λ (Ideal.Quotient.mk J (linP x) * a.1 * (c • b.1)) = c * _
              rw [mul_smul_comm, map_smul, smul_eq_mul] }
        map_add' := fun a1 a2 => by ext b; simp [mul_add, add_mul]
        map_smul' := fun c a => by
          ext b
          change Λ (Ideal.Quotient.mk J (linP x) * (c • a.1) * b.1) =
            c * Λ (Ideal.Quotient.mk J (linP x) * a.1 * b.1)
          rw [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul] }
    have hs_ker : (⟨s, hs_mA⟩ : mA) ∈ LinearMap.ker B := by
      rw [LinearMap.mem_ker]
      ext ⟨b, hb⟩
      change Λ (Ideal.Quotient.mk J (linP x) * s * b) = 0
      rw [mul_assoc, hs_soc b hb, mul_zero, map_zero]
    have hker_pos : 1 ≤ Module.finrank K (LinearMap.ker B) := by
      have hne0 : (⟨s, hs_mA⟩ : mA) ≠ 0 := fun h => hs_ne (congrArg Subtype.val h)
      have hbot : LinearMap.ker B ≠ ⊥ := fun hbot => hne0 (by rw [hbot] at hs_ker; exact hs_ker)
      exact Nat.pos_of_ne_zero (fun h0 => hbot (Submodule.finrank_eq_zero.mp h0))
    have hB_range_le : Module.finrank K (LinearMap.range B) ≤ schemeLen (D.comp q) - 2 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker B
      omega
    let e : Fin k × Fin m ≃ Fin (k * m) := finProdFinEquiv
    let M : Matrix (Fin (k * m)) (Fin (k * m)) K :=
      (hessianUMatrix (D.Fcomp q) x).submatrix e.symm e.symm
    have hrank_eq : (hessianUMatrix (D.Fcomp q) x).rank = M.rank :=
      (rank_submatrix_equiv e (hessianUMatrix (D.Fcomp q) x)).symm
    let T : (⊤ : Submodule K (Fin (k * m) → K)) →ₗ[K] mA :=
      { toFun := fun ξ =>
          ⟨Ideal.Quotient.mk J (linU (ξ.1 ∘ e)), (hmA_iff _).mpr (by
            rw [eval_linU]
            exact Finset.sum_eq_zero fun p _ => by simp [hon p])⟩
        map_add' := fun ξ1 ξ2 => by
          apply Subtype.ext
          change Ideal.Quotient.mk J (linU ((ξ1.1 + ξ2.1) ∘ e)) =
            Ideal.Quotient.mk J (linU (ξ1.1 ∘ e)) + Ideal.Quotient.mk J (linU (ξ2.1 ∘ e))
          rw [show (ξ1.1 + ξ2.1) ∘ e = (ξ1.1 ∘ e) + (ξ2.1 ∘ e) from rfl, linU_add, map_add]
        map_smul' := fun c ξ => by
          apply Subtype.ext
          change Ideal.Quotient.mk J (linU ((c • ξ.1) ∘ e)) =
            c • Ideal.Quotient.mk J (linU (ξ.1 ∘ e))
          rw [show (c • ξ.1) ∘ e = c • (ξ.1 ∘ e) from rfl, linU_smul,
            ← MvPolynomial.smul_eq_C_mul]
          exact map_smul (Ideal.Quotient.mkₐ K J) c _ }
    have hfac : ∀ ξ η : (⊤ : Submodule K (Fin (k * m) → K)), M.toBilin' ξ.1 η.1 = B (T ξ) (T η) := by
      intro ξ η
      have h1 : M.toBilin' ξ.1 η.1 = dotProduct (ξ.1 ∘ e) ((hessianUMatrix (D.Fcomp q) x).mulVec (η.1 ∘ e)) := by
        simp only [Matrix.toBilin'_apply', M, dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
        rw [← e.sum_comp]
        refine Finset.sum_congr rfl fun p _ => ?_
        congr 1
        rw [← e.sum_comp]
        refine Finset.sum_congr rfl fun p' _ => ?_
        simp
      rw [h1, hessianUMatrix_mulVec_dotProduct]
      have hdeg3 : (linP x * linU (ξ.1 ∘ e) * linU (η.1 ∘ e)).IsHomogeneous 3 := by
        have h12 := (linP_isHomogeneous (K := K) (k := k) (m := m) x).mul
          (linU_isHomogeneous (ξ.1 ∘ e))
        exact h12.mul (linU_isHomogeneous (η.1 ∘ e))
      have hΛ3 := hΛ 3 le_rfl _ hdeg3
      simp only [Nat.sub_self, pow_zero, one_mul] at hΛ3
      rw [← hΛ3]
      change Λ (Ideal.Quotient.mk J (linP x * linU (ξ.1 ∘ e) * linU (η.1 ∘ e))) =
        Λ (Ideal.Quotient.mk J (linP x) * Ideal.Quotient.mk J (linU (ξ.1 ∘ e)) *
          Ideal.Quotient.mk J (linU (η.1 ∘ e)))
      simp only [map_mul]
    have hM_rank : M.rank ≤ Module.finrank K (LinearMap.range (M.toBilin'.restrict ⊤)) := by
      have hsub := proof_lem_3_2_submatrix_rank M ((hessianUMatrix_isSymm _ _).submatrix e.symm)
        ⊤ (by rw [finrank_top, Module.finrank_pi, Fintype.card_fin, add_zero])
      simpa using hsub
    rw [hrank_eq]
    exact le_trans (le_trans hM_rank (hrank_factor_sub M ⊤ T B hfac)) hB_range_le
  · intro hoff
    -- Off-line: pick `p₀` with `D.pt q (Sum.inr p₀) ≠ 0`, set `y₀ = C (u_q p₀)⁻¹ * X (Sum.inr p₀)`.
    have hex_p : ∃ p₀ : Fin k × Fin m, D.pt q (Sum.inr p₀) ≠ 0 := by
      by_contra hno
      exact hoff fun p => by by_contra h; exact hno ⟨p, h⟩
    obtain ⟨p₀, hp₀⟩ := hex_p
    let y₀ : MvPolynomial (VarIdx k m) K :=
      MvPolynomial.C (D.pt q (Sum.inr p₀))⁻¹ * MvPolynomial.X (Sum.inr p₀)
    have hy₀_hom : y₀.IsHomogeneous 1 := by
      simpa using (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X _ _)
    have hy₀_ev : MvPolynomial.eval (D.pt q) y₀ = 1 := by
      simp [y₀, inv_mul_cancel₀ hp₀]
    have hnzd := localScheme_nzd (D.comp_local q) hy₀_hom hy₀_ev
    obtain ⟨hlocA, hfinA, hmA_iff, hmA_fin, hnilp⟩ := localScheme_isLocalRing (D.comp_local q) hy₀_hom hy₀_ev
    let J := D.comp q ⊔ Ideal.span ({y₀ - 1} : Set (MvPolynomial (VarIdx k m) K))
    let A := MvPolynomial (VarIdx k m) K ⧸ J
    let _ := hlocA
    have _ : FiniteDimensional K A := Module.finite_of_finrank_pos (hfinA.symm ▸ hpos)
    let mA : Submodule K A := (IsLocalRing.maximalIdeal A).restrictScalars K
    have hmA_fin' : Module.finrank K mA + 1 = schemeLen (D.comp q) := hmA_fin
    let e : Fin k × Fin m ≃ Fin (k * m) := finProdFinEquiv
    let M : Matrix (Fin (k * m)) (Fin (k * m)) K :=
      (hessianUMatrix (D.Fcomp q) x).submatrix e.symm e.symm
    have hrank_eq : (hessianUMatrix (D.Fcomp q) x).rank = M.rank :=
      (rank_submatrix_equiv e (hessianUMatrix (D.Fcomp q) x)).symm
    let evU : (Fin (k * m) → K) →ₗ[K] K :=
      { toFun := fun ξ => dotProduct (ξ ∘ e) (fun p => D.pt q (Sum.inr p))
        map_add' := fun ξ1 ξ2 => add_dotProduct (ξ1 ∘ e) (ξ2 ∘ e) _
        map_smul' := fun c ξ => smul_dotProduct c (ξ ∘ e) _ }
    let S : Submodule K (Fin (k * m) → K) := LinearMap.ker evU
    have hS_codim : Module.finrank K S + 1 = k * m := by
      have hsurj : Function.Surjective evU := by
        intro c
        refine ⟨(c * (D.pt q (Sum.inr p₀))⁻¹) • Pi.single (e p₀) 1, ?_⟩
        simp only [evU, LinearMap.coe_mk, AddHom.coe_mk, dotProduct]
        rw [Finset.sum_eq_single p₀]
        · simp [inv_mul_cancel_right₀ hp₀]
        · intro p _ hp
          have hne : e p ≠ e p₀ := fun h => hp (e.injective h)
          simp [Pi.single_eq_of_ne hne]
        · intro h; exact (h (Finset.mem_univ p₀)).elim
      have hrn := LinearMap.finrank_range_add_finrank_ker evU
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, Module.finrank_pi,
        Fintype.card_fin] at hrn
      change 1 + Module.finrank K S = k * m at hrn
      omega
    by_cases hlen1 : schemeLen (D.comp q) = 1
    · have hmA_bot : mA = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      have hS_ker : S ≤ LinearMap.ker M.mulVecLin := by
        intro ξ hξ
        rw [LinearMap.mem_ker]
        ext i
        have h1 : M.mulVecLin ξ i = dotProduct (Pi.single i 1) (M.mulVec ξ) := by
          simp [dotProduct, Pi.single_apply]
        rw [h1]
        have h2 : dotProduct (Pi.single i 1) (M.mulVec ξ) =
            MvPolynomial.constantCoeff
              (apolarAct (linP x * linU (Pi.single i 1 ∘ e) * linU (ξ ∘ e)) (D.Fcomp q)) := by
          rw [← hessianUMatrix_mulVec_dotProduct]
          simp only [M, dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
          rw [← e.sum_comp]
          refine Finset.sum_congr rfl fun p _ => ?_
          congr 1
          rw [← e.sum_comp]
          refine Finset.sum_congr rfl fun p' _ => ?_
          simp
        rw [h2]
        have hlin_mA : Ideal.Quotient.mk J (linU (ξ ∘ e)) ∈ mA :=
          (hmA_iff _).mpr (by rw [eval_linU]; exact hξ)
        have hlin_0 : Ideal.Quotient.mk J (linU (ξ ∘ e)) = 0 := by
          have : Ideal.Quotient.mk J (linU (ξ ∘ e)) ∈ (⊥ : Submodule K A) := hmA_bot ▸ hlin_mA
          exact this
        have hlin_I : linU (ξ ∘ e) ∈ D.comp q :=
          mem_ideal_of_mem_sup_span_sub_one (D.comp_local q).1.1 hy₀_hom hnzd
            (linU_isHomogeneous _) (Ideal.Quotient.eq_zero_iff_mem.mp hlin_0)
        rw [D.Fcomp_apolar q _ ((D.comp q).mul_mem_left _ hlin_I), map_zero]
        rfl
      have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
      rw [Module.finrank_pi, Fintype.card_fin] at hrn
      have hker_ge : Module.finrank K S ≤ Module.finrank K (LinearMap.ker M.mulVecLin) :=
        Submodule.finrank_mono hS_ker
      rw [hrank_eq, hlen1]
      change Module.finrank K (LinearMap.range M.mulVecLin) ≤ 1
      omega
    · have hlen2 : 2 ≤ schemeLen (D.comp q) := by omega
      have hmA_ne : IsLocalRing.maximalIdeal A ≠ ⊥ := by
        intro hbot
        have h0 : Module.finrank K mA = 0 := by
          change Module.finrank K ((IsLocalRing.maximalIdeal A).restrictScalars K) = 0
          rw [hbot]; exact finrank_bot K A
        omega
      obtain ⟨s, hs_mA, hs_ne, hs_soc⟩ := exists_nonzero_socle_of_isLocalRing hnilp hmA_ne
      obtain ⟨Λ, hΛ⟩ := exists_local_duality_functional (D.comp_local q).1 hy₀_hom hnzd hF3 (D.Fcomp_apolar q)
      let B : mA →ₗ[K] (mA →ₗ[K] K) :=
        { toFun := fun a =>
            { toFun := fun b => Λ (Ideal.Quotient.mk J (linP x) * a.1 * b.1)
              map_add' := fun b1 b2 => by simp [mul_add]
              map_smul' := fun c b => by
                change Λ (Ideal.Quotient.mk J (linP x) * a.1 * (c • b.1)) = c * _
                rw [mul_smul_comm, map_smul, smul_eq_mul] }
          map_add' := fun a1 a2 => by ext b; simp [mul_add, add_mul]
          map_smul' := fun c a => by
            ext b
            change Λ (Ideal.Quotient.mk J (linP x) * (c • a.1) * b.1) =
              c * Λ (Ideal.Quotient.mk J (linP x) * a.1 * b.1)
            rw [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul] }
      have hs_ker : (⟨s, hs_mA⟩ : mA) ∈ LinearMap.ker B := by
        rw [LinearMap.mem_ker]
        ext ⟨b, hb⟩
        change Λ (Ideal.Quotient.mk J (linP x) * s * b) = 0
        rw [mul_assoc, hs_soc b hb, mul_zero, map_zero]
      have hker_pos : 1 ≤ Module.finrank K (LinearMap.ker B) := by
        have hne0 : (⟨s, hs_mA⟩ : mA) ≠ 0 := fun h => hs_ne (congrArg Subtype.val h)
        have hbot : LinearMap.ker B ≠ ⊥ := fun hbot => hne0 (by rw [hbot] at hs_ker; exact hs_ker)
        exact Nat.pos_of_ne_zero (fun h0 => hbot (Submodule.finrank_eq_zero.mp h0))
      have hB_range_le : Module.finrank K (LinearMap.range B) ≤ schemeLen (D.comp q) - 2 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker B
        omega
      let T : S →ₗ[K] mA :=
        { toFun := fun ξ =>
            ⟨Ideal.Quotient.mk J (linU (ξ.1 ∘ e)), (hmA_iff _).mpr (by rw [eval_linU]; exact ξ.2)⟩
          map_add' := fun ξ1 ξ2 => by
            apply Subtype.ext
            change Ideal.Quotient.mk J (linU ((ξ1.1 + ξ2.1) ∘ e)) =
              Ideal.Quotient.mk J (linU (ξ1.1 ∘ e)) + Ideal.Quotient.mk J (linU (ξ2.1 ∘ e))
            rw [show (ξ1.1 + ξ2.1) ∘ e = (ξ1.1 ∘ e) + (ξ2.1 ∘ e) from rfl, linU_add, map_add]
          map_smul' := fun c ξ => by
            apply Subtype.ext
            change Ideal.Quotient.mk J (linU ((c • ξ.1) ∘ e)) =
              c • Ideal.Quotient.mk J (linU (ξ.1 ∘ e))
            rw [show (c • ξ.1) ∘ e = c • (ξ.1 ∘ e) from rfl, linU_smul,
              ← MvPolynomial.smul_eq_C_mul]
            exact map_smul (Ideal.Quotient.mkₐ K J) c _ }
      have hfac : ∀ ξ η : S, M.toBilin' ξ.1 η.1 = B (T ξ) (T η) := by
        intro ξ η
        have h1 : M.toBilin' ξ.1 η.1 = dotProduct (ξ.1 ∘ e) ((hessianUMatrix (D.Fcomp q) x).mulVec (η.1 ∘ e)) := by
          simp only [Matrix.toBilin'_apply', M, dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
          rw [← e.sum_comp]
          refine Finset.sum_congr rfl fun p _ => ?_
          congr 1
          rw [← e.sum_comp]
          refine Finset.sum_congr rfl fun p' _ => ?_
          simp
        rw [h1, hessianUMatrix_mulVec_dotProduct]
        have hdeg3 : (linP x * linU (ξ.1 ∘ e) * linU (η.1 ∘ e)).IsHomogeneous 3 :=
          ((linP_isHomogeneous (K := K) (k := k) (m := m) x).mul
            (linU_isHomogeneous (ξ.1 ∘ e))).mul (linU_isHomogeneous (η.1 ∘ e))
        have hΛ3 := hΛ 3 le_rfl _ hdeg3
        simp only [Nat.sub_self, pow_zero, one_mul] at hΛ3
        rw [← hΛ3]
        change Λ (Ideal.Quotient.mk J (linP x * linU (ξ.1 ∘ e) * linU (η.1 ∘ e))) =
          Λ (Ideal.Quotient.mk J (linP x) * Ideal.Quotient.mk J (linU (ξ.1 ∘ e)) *
            Ideal.Quotient.mk J (linU (η.1 ∘ e)))
        simp only [map_mul]
      have hsub := proof_lem_3_2_submatrix_rank M ((hessianUMatrix_isSymm _ _).submatrix e.symm)
        S hS_codim
      have hres_le := hrank_factor_sub M S T B hfac
      rw [hrank_eq]
      omega

/-! ### 6. Proof of Lemma 3.3 (`lem_3_3_offline_impl`) -/

theorem lem_3_3_offline_impl [CharZero K] [IsAlgClosed K]
    {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {L : Fin k → Fin 2 → K} (hL : PairwiseNonProp L)
    (D : CubicDecomp K m L) (q : D.idx) (hoff : ¬ OnLine (D.pt q)) :
    compUDim (D.Fcomp q) ≤ compSurplus (D.comp q) (D.Fcomp q) + 2 * decompOmega D + 5 := by
  have hbud := lem_3_1_budget_impl hk hm hL D
  have hpriv_dim : compUDim (D.Fcomp q) - decompOmega D ≤ Module.finrank K (privateAnn D q) :=
    (hbud.2.2.2.2.2 q).1
  have hpriv_act : ∀ ξ ∈ privateAnn D q,
      apolarAct (linU ξ) (D.Fcomp q) = apolarAct (linU ξ) (formF (m := m) 3 L) :=
    (hbud.2.2.2.2.2 q).2
  have hle_len : compUDim (D.Fcomp q) ≤ schemeLen (D.comp q) := hbud.1 q
  -- Pick `p₀` with `u_q p₀ ≠ 0`.
  let uq : Fin k × Fin m → K := fun p => D.pt q (Sum.inr p)
  have hex_p : ∃ p₀ : Fin k × Fin m, uq p₀ ≠ 0 := by
    by_contra hno
    exact hoff fun p => by by_contra h; exact hno ⟨p, h⟩
  obtain ⟨p₀, hp₀⟩ := hex_p
  let y₀ : MvPolynomial (VarIdx k m) K := MvPolynomial.C (uq p₀)⁻¹ * MvPolynomial.X (Sum.inr p₀)
  have hy₀_hom : y₀.IsHomogeneous 1 := by
    simpa using (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X _ _)
  have hy₀_ev : MvPolynomial.eval (D.pt q) y₀ = 1 := by
    simp [y₀, uq, inv_mul_cancel₀ hp₀]
  have hnzd := localScheme_nzd (D.comp_local q) hy₀_hom hy₀_ev
  obtain ⟨hlocA, hfinA, hmA_iff, hmA_fin, _⟩ := localScheme_isLocalRing (D.comp_local q) hy₀_hom hy₀_ev
  let J := D.comp q ⊔ Ideal.span ({y₀ - 1} : Set (MvPolynomial (VarIdx k m) K))
  let A := MvPolynomial (VarIdx k m) K ⧸ J
  let _ := hlocA
  have _ : FiniteDimensional K A := Module.finite_of_finrank_pos (hfinA.symm ▸ (schemeLen_pos (D.comp_local q).1).1)
  have hF3 : (D.Fcomp q).IsHomogeneous 3 :=
    (MvPolynomial.mem_homogeneousSubmodule 3 _).mp (D.Fcomp_homog q)
  obtain ⟨Λ, hΛ⟩ := exists_local_duality_functional (D.comp_local q).1 hy₀_hom hnzd hF3 (D.Fcomp_apolar q)
  let mA : Submodule K A := (IsLocalRing.maximalIdeal A).restrictScalars K
  have hmA_fin' : Module.finrank K mA + 1 = schemeLen (D.comp q) := hmA_fin
  -- Hyperplane `S_U = {ξ | dotProduct ξ uq = 0}` has codimension `1`.
  let S_U : Submodule K (Fin k × Fin m → K) := orthSub (Submodule.span K {uq})
  have hSU_mem : ∀ ξ, ξ ∈ S_U ↔ dotProduct ξ uq = 0 := fun ξ => by
    constructor
    · intro h; exact h uq (Submodule.mem_span_singleton_self uq)
    · intro h u hu
      rw [Submodule.mem_span_singleton] at hu
      obtain ⟨c, rfl⟩ := hu
      rw [dotProduct_smul, h, smul_zero]
  have hSU_codim : Module.finrank K S_U + 1 = k * m := by
    have h1 := finrank_orthSub_add (Submodule.span K {uq})
    have hne : uq ≠ 0 := fun h0 => hp₀ (congrFun h0 p₀)
    rw [finrank_span_singleton hne, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
    exact h1
  let K0 : Submodule K (Fin k × Fin m → K) := privateAnn D q ⊓ S_U
  have hK0_dim : compUDim (D.Fcomp q) - decompOmega D - 1 ≤ Module.finrank K K0 := by
    have hsup : Module.finrank K ↥(privateAnn D q ⊔ S_U) + Module.finrank K K0 =
        Module.finrank K (privateAnn D q) + Module.finrank K S_U :=
      Submodule.finrank_sup_add_finrank_inf_eq (privateAnn D q) S_U
    have hsup_le : Module.finrank K ↥(privateAnn D q ⊔ S_U) ≤ k * m := by
      have := Submodule.finrank_le (privateAnn D q ⊔ S_U)
      simpa [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] using this
    omega
  -- If `finrank K K0 ≤ 1`, then `compUDim ≤ decompOmega + 2 ≤ compSurplus + 2 * decompOmega + 5`.
  by_cases hsmall : Module.finrank K K0 ≤ 1
  · unfold compSurplus; omega
  -- Otherwise `2 ≤ finrank K K0`: run the exact rank-nullity bound on `Φ : mA →ₗ[K] (S_U →ₗ[K] K)`!
  obtain ⟨x_s, hx_s⟩ := exists_generic_linP hL
  let c_s : K := MvPolynomial.eval (D.pt q) (linP x_s)
  let x_H : MvPolynomial (VarIdx k m) K := linP x_s - MvPolynomial.C c_s * y₀
  have hxH_mA : Ideal.Quotient.mk J x_H ∈ mA := (hmA_iff x_H).mpr (by simp [x_H, c_s, hy₀_ev])
  have hy0_one : Ideal.Quotient.mk J y₀ = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk J), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
  -- Key identity 1: for all `ξ ∈ K0` and `η ∈ S_U`, `Λ (mk (linU ξ) * mk (linU η)) = 0`.
  have hdeg2_zero : ∀ ξ ∈ K0, ∀ η ∈ S_U,
      Λ (Ideal.Quotient.mk J (linU ξ) * Ideal.Quotient.mk J (linU η)) = 0 := by
    intro ξ hξ η _
    rw [← map_mul]
    have h2 : (linU ξ * linU η).IsHomogeneous 2 :=
      (linU_isHomogeneous ξ).mul (linU_isHomogeneous η)
    have hΛ2 := hΛ 2 (by norm_num) _ h2
    simp only [Nat.reduceSub, pow_one] at hΛ2
    rw [hΛ2]
    have hact : apolarAct (y₀ * (linU ξ * linU η)) (D.Fcomp q) = 0 := by
      rw [show y₀ * (linU ξ * linU η) = (y₀ * linU η) * linU ξ by ring, apolarAct_mul,
        hpriv_act ξ hξ.1]
      dsimp only [y₀]
      rw [mul_assoc, ← MvPolynomial.smul_eq_C_mul, apolarAct_smul_left,
        apolarAct_X_inr_linU_formF3_eq_zero L p₀ ξ η, smul_zero]
    rw [hact, map_zero]
  -- Key identity 2: for all `ξ ∈ K0` and `η ∈ S_U`,
  -- `Λ (mk x_H * mk (linU ξ) * mk (linU η)) = dotProduct η (fun p => 2 * (x_s 0 * L p.1 0 + x_s 1 * L p.1 1) * ξ p)`.
  have hdeg3_val : ∀ ξ ∈ K0, ∀ η ∈ S_U,
      Λ (Ideal.Quotient.mk J x_H * Ideal.Quotient.mk J (linU ξ) * Ideal.Quotient.mk J (linU η)) =
        dotProduct η (fun p => 2 * (x_s 0 * L p.1 0 + x_s 1 * L p.1 1) * ξ p) := by
    intro ξ hξ η hη
    have hxH_mk : Ideal.Quotient.mk J x_H =
        Ideal.Quotient.mk J (linP x_s) - c_s • (1 : A) := by
      dsimp only [x_H]
      rw [map_sub, ← MvPolynomial.smul_eq_C_mul]
      have hsm : Ideal.Quotient.mk J (c_s • y₀) = c_s • Ideal.Quotient.mk J y₀ :=
        map_smul (Ideal.Quotient.mkₐ K J) c_s y₀
      rw [hsm, hy0_one]
    rw [hxH_mk, sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, map_sub, map_smul,
      hdeg2_zero ξ hξ η hη, smul_zero, sub_zero, ← map_mul, ← map_mul]
    have h3 : (linP x_s * linU ξ * linU η).IsHomogeneous 3 :=
      ((linP_isHomogeneous (K := K) (k := k) (m := m) x_s).mul (linU_isHomogeneous ξ)).mul
        (linU_isHomogeneous η)
    have hΛ3 := hΛ 3 le_rfl _ h3
    simp only [Nat.sub_self, pow_zero, one_mul] at hΛ3
    rw [hΛ3]
    have hact : apolarAct (linP x_s * linU ξ * linU η) (D.Fcomp q) =
        apolarAct (linP x_s * linU ξ * linU η) (formF (m := m) 3 L) := by
      rw [show linP x_s * linU ξ * linU η = (linP x_s * linU η) * linU ξ by ring,
        apolarAct_mul, hpriv_act ξ hξ.1, ← apolarAct_mul]
    rw [hact, constantCoeff_apolarAct_linP_linU_linU_formF3]
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun p _ => by ring
  -- Define `Φ : mA →ₗ[K] (S_U →ₗ[K] K)`, `T : K0 →ₗ[K] mA`, `T' : K0 →ₗ[K] mA`.
  let Φ : mA →ₗ[K] (S_U →ₗ[K] K) :=
    { toFun := fun a =>
        { toFun := fun η => Λ (a.1 * Ideal.Quotient.mk J (linU η.1))
          map_add' := fun η1 η2 => by
            change Λ (a.1 * Ideal.Quotient.mk J (linU (η1.1 + η2.1))) = _
            rw [linU_add, map_add, mul_add, map_add]
          map_smul' := fun c η => by
            change Λ (a.1 * Ideal.Quotient.mk J (linU (c • η.1))) =
              c * Λ (a.1 * Ideal.Quotient.mk J (linU η.1))
            rw [linU_smul, ← MvPolynomial.smul_eq_C_mul]
            have hsm : Ideal.Quotient.mk J (c • linU η.1) = c • Ideal.Quotient.mk J (linU η.1) :=
              map_smul (Ideal.Quotient.mkₐ K J) c (linU η.1)
            rw [hsm, mul_smul_comm, map_smul, smul_eq_mul] }
      map_add' := fun a1 a2 => by ext η; simp [add_mul]
      map_smul' := fun c a => by
        ext η
        change Λ ((c • a.1) * Ideal.Quotient.mk J (linU η.1)) =
          c * Λ (a.1 * Ideal.Quotient.mk J (linU η.1))
        rw [smul_mul_assoc, map_smul, smul_eq_mul] }
  let T : K0 →ₗ[K] mA :=
    { toFun := fun ξ => ⟨Ideal.Quotient.mk J (linU ξ.1), (hmA_iff _).mpr (by
        rw [eval_linU]; exact (hSU_mem ξ.1).mp ξ.2.2)⟩
      map_add' := fun ξ1 ξ2 => by
        apply Subtype.ext
        change Ideal.Quotient.mk J (linU (ξ1.1 + ξ2.1)) =
          Ideal.Quotient.mk J (linU ξ1.1) + Ideal.Quotient.mk J (linU ξ2.1)
        rw [linU_add, map_add]
      map_smul' := fun c ξ => by
        apply Subtype.ext
        change Ideal.Quotient.mk J (linU (c • ξ.1)) = c • Ideal.Quotient.mk J (linU ξ.1)
        rw [linU_smul, ← MvPolynomial.smul_eq_C_mul]
        exact map_smul (Ideal.Quotient.mkₐ K J) c _ }
  let T' : K0 →ₗ[K] mA :=
    { toFun := fun ξ => ⟨Ideal.Quotient.mk J x_H * (T ξ).1,
        (IsLocalRing.maximalIdeal A).mul_mem_left _ (T ξ).2⟩
      map_add' := fun ξ1 ξ2 => by apply Subtype.ext; simp [mul_add]
      map_smul' := fun c ξ => by
        apply Subtype.ext
        change Ideal.Quotient.mk J x_H * (T (c • ξ)).1 = c • (Ideal.Quotient.mk J x_H * (T ξ).1)
        rw [map_smul]
        change Ideal.Quotient.mk J x_H * (c • (T ξ).1) = c • (Ideal.Quotient.mk J x_H * (T ξ).1)
        rw [mul_smul_comm] }
  -- Bound `finrank (ker (Φ.comp T')) ≤ 1`:
  let Dmap : K0 →ₗ[K] (Fin k × Fin m → K) :=
    { toFun := fun ξ p => 2 * (x_s 0 * L p.1 0 + x_s 1 * L p.1 1) * ξ.1 p
      map_add' := fun ξ1 ξ2 => by ext p; simp [mul_add]
      map_smul' := fun c ξ => by ext p; simp; ring }
  have hDmap_inj : Function.Injective Dmap := by
    rw [injective_iff_map_eq_zero]
    intro ξ hξ
    apply Subtype.ext
    funext p
    have hp := congrFun hξ p
    simp only [Dmap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hp
    have hne : 2 * (x_s 0 * L p.1 0 + x_s 1 * L p.1 1) ≠ 0 := mul_ne_zero two_ne_zero (hx_s p.1)
    exact (mul_eq_zero.mp hp).resolve_left hne
  have hker_Ψ_le : Module.finrank K (LinearMap.ker (Φ.comp T')) ≤ 1 := by
    have hmap_le : (LinearMap.ker (Φ.comp T')).map Dmap ≤ Submodule.span K {uq} := by
      rintro _ ⟨ξ, hξ, rfl⟩
      rw [← orthSub_orthSub (Submodule.span K {uq})]
      intro η hη
      have h0 : Φ (T' ξ) ⟨η, hη⟩ = 0 := by
        have hξ' : (Φ.comp T') ξ = 0 := hξ
        exact LinearMap.congr_fun hξ' ⟨η, hη⟩
      change Λ (Ideal.Quotient.mk J x_H * Ideal.Quotient.mk J (linU ξ.1) * Ideal.Quotient.mk J (linU η)) = 0 at h0
      rw [hdeg3_val ξ.1 ξ.2 η hη, dotProduct_comm] at h0
      exact h0
    have hfin1 : Module.finrank K ((LinearMap.ker (Φ.comp T')).map Dmap) =
        Module.finrank K (LinearMap.ker (Φ.comp T')) := by
      let fD : LinearMap.ker (Φ.comp T') →ₗ[K] (Fin k × Fin m → K) :=
        Dmap.comp (LinearMap.ker (Φ.comp T')).subtype
      have hfD_inj : Function.Injective fD :=
        hDmap_inj.comp Subtype.val_injective
      have hrange : LinearMap.range fD = (LinearMap.ker (Φ.comp T')).map Dmap := by
        ext v; simp [fD, LinearMap.mem_range, Submodule.mem_map]
      rw [← hrange]
      exact (LinearEquiv.ofInjective fD hfD_inj).finrank_eq.symm
    have hfin2 : Module.finrank K ((LinearMap.ker (Φ.comp T')).map Dmap) ≤
        Module.finrank K (Submodule.span K {uq}) := Submodule.finrank_mono hmap_le
    have hfin3 : Module.finrank K (Submodule.span K {uq}) = 1 :=
      finrank_span_singleton (fun h0 => hp₀ (congrFun h0 p₀))
    omega
  have hrange_Φ_ge : Module.finrank K K0 - 1 ≤ Module.finrank K (LinearMap.range Φ) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (Φ.comp T')
    have h2 : LinearMap.range (Φ.comp T') ≤ LinearMap.range Φ := LinearMap.range_comp_le_range T' Φ
    have h3 : Module.finrank K (LinearMap.range (Φ.comp T')) ≤ Module.finrank K (LinearMap.range Φ) :=
      Submodule.finrank_mono h2
    omega
  have hker_T_le : LinearMap.ker T ≤ LinearMap.ker (Φ.comp T') := by
    intro ξ hξ
    rw [LinearMap.mem_ker] at hξ ⊢
    ext η
    change Λ (Ideal.Quotient.mk J x_H * (T ξ).1 * Ideal.Quotient.mk J (linU η.1)) = 0
    rw [hξ]
    simp
  have hrange_T_le_ker_Φ : LinearMap.range T ≤ LinearMap.ker Φ := by
    rintro _ ⟨ξ, rfl⟩
    rw [LinearMap.mem_ker]
    ext η
    exact hdeg2_zero ξ.1 ξ.2 η.1 η.2
  have hker_Φ_ge : Module.finrank K K0 - 1 ≤ Module.finrank K (LinearMap.ker Φ) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker T
    have h2 : Module.finrank K (LinearMap.ker T) ≤ Module.finrank K (LinearMap.ker (Φ.comp T')) :=
      Submodule.finrank_mono hker_T_le
    have h3 : Module.finrank K (LinearMap.range T) ≤ Module.finrank K (LinearMap.ker Φ) :=
      Submodule.finrank_mono hrange_T_le_ker_Φ
    omega
  have hrn_Φ := LinearMap.finrank_range_add_finrank_ker Φ
  unfold compSurplus
  omega

/-! ### 7. Proof of Lemma 3.4 (`lem_3_4_s0_impl`) -/

theorem lem_3_4_s0_impl [CharZero K] [IsAlgClosed K]
    {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {L : Fin k → Fin 2 → K} (hL : PairwiseNonProp L)
    (D : CubicDecomp K m L) :
    Module.finrank K ((Fin k × Fin m → K) ⧸ decompUbig D) ≤
      2 * decompOmega D ^ 2 + 5 * decompOmega D := by
  classical
  have hbud := lem_3_1_budget_impl hk hm hL D
  let Ubig := decompUbig D
  let Urem := (Fin k × Fin m → K) ⧸ Ubig
  let πrem : (Fin k × Fin m → K) →ₗ[K] Urem := Submodule.mkQ Ubig
  let S0 : Finset D.idx := Finset.univ.filter (fun q => compSurplus (D.comp q) (D.Fcomp q) = 0)
  let Sbig : Finset D.idx := Finset.univ.filter (fun q => 1 ≤ compSurplus (D.comp q) (D.Fcomp q))
  let Wbar : D.idx → Submodule K Urem := fun q => (compUImage (D.Fcomp q)).map πrem
  let S0' : Finset D.idx := S0.filter (fun q => Wbar q ≠ ⊥)
  -- Every `q ∈ S0` has `¬ OnLine (D.pt q)` and `compUDim (D.Fcomp q) ≤ 2 * decompOmega D + 5`.
  have hS0_dim : ∀ q ∈ S0, compUDim (D.Fcomp q) ≤ 2 * decompOmega D + 5 := by
    intro q hq
    have hsurp0 : compSurplus (D.comp q) (D.Fcomp q) = 0 := (Finset.mem_filter.mp hq).2
    have hoff : ¬ OnLine (D.pt q) := fun hon => by
      have := hbud.2.1 q hon; omega
    have h3 := lem_3_3_offline_impl hk hm hL D q hoff
    omega
  -- `⨆ q ∈ S0', Wbar q = ⊤` in `Urem`.
  have hspan_Urem : (⨆ q ∈ S0', Wbar q) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective Ubig x
    have hu_top : u ∈ ⨆ q : D.idx, compUImage (D.Fcomp q) := by
      rw [hbud.2.2.1]; exact Submodule.mem_top
    refine Submodule.iSup_induction' (p := fun q => compUImage (D.Fcomp q))
      (motive := fun u _ => πrem u ∈ ⨆ q ∈ S0', Wbar q)
      (fun q w hw => ?_)
      (by simp)
      (fun u1 u2 _ _ h1 h2 => by rw [map_add]; exact Submodule.add_mem _ h1 h2)
      hu_top
    by_cases hsurp : 1 ≤ compSurplus (D.comp q) (D.Fcomp q)
    · have hwbig : w ∈ Ubig := Submodule.mem_iSup_of_mem q (Submodule.mem_iSup_of_mem hsurp hw)
      have h0 : πrem w = 0 := (Submodule.Quotient.mk_eq_zero Ubig).mpr hwbig
      rw [h0]
      exact Submodule.zero_mem _
    · have hqS0 : q ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ q, by omega⟩
      by_cases hWb : Wbar q = ⊥
      · have hw0 : πrem w = 0 := by
          have : πrem w ∈ (⊥ : Submodule K Urem) := hWb ▸ Submodule.mem_map_of_mem hw
          exact this
        rw [hw0]
        exact Submodule.zero_mem _
      · have hqS0' : q ∈ S0' := Finset.mem_filter.mpr ⟨hqS0, hWb⟩
        exact Submodule.mem_iSup_of_mem q (Submodule.mem_iSup_of_mem hqS0' (Submodule.mem_map_of_mem hw))
  -- Compute `ω_big` and `ω_0` and verify `ω_big + ω_0 ≤ decompOmega D`.
  let R := Module.finrank K Urem
  let ωbig := ∑ q ∈ S0, Module.finrank K (compUImage (D.Fcomp q) ⊓ Ubig : Submodule K (Fin k × Fin m → K))
  have hWbar_dim : ∀ q : D.idx,
      Module.finrank K (Wbar q) +
        Module.finrank K (compUImage (D.Fcomp q) ⊓ Ubig : Submodule K (Fin k × Fin m → K)) =
        compUDim (D.Fcomp q) := by
    intro q
    let f := πrem.comp (compUImage (D.Fcomp q)).subtype
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    have hrange : LinearMap.range f = Wbar q := by
      ext y; simp [f, Wbar, LinearMap.mem_range, Submodule.mem_map]
    have hker : Module.finrank K (LinearMap.ker f) =
        Module.finrank K (compUImage (D.Fcomp q) ⊓ Ubig : Submodule K (Fin k × Fin m → K)) := by
      have e : LinearMap.ker f ≃ₗ[K] (compUImage (D.Fcomp q) ⊓ Ubig : Submodule K (Fin k × Fin m → K)) :=
        { toFun := fun x => ⟨x.1.1, x.1.2, (Submodule.Quotient.mk_eq_zero Ubig).mp x.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun y => ⟨⟨y.1, y.2.1⟩, (Submodule.Quotient.mk_eq_zero Ubig).mpr y.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact e.finrank_eq
    rw [hrange, hker] at hrn
    exact hrn
  have hsum_Wbar_ge_R : R ≤ ∑ q ∈ S0', Module.finrank K (Wbar q) := by
    have h1 := finrank_iSup_le_sum (fun q : {x // x ∈ S0'} => Wbar q.1)
    have hsup_eq : (⨆ q : {x // x ∈ S0'}, Wbar q.1) = ⊤ := by
      simpa [iSup_subtype] using hspan_Urem
    rw [hsup_eq, finrank_top] at h1
    rw [Finset.sum_coe_sort S0' (fun q => Module.finrank K (Wbar q))] at h1
    exact h1
  let ω0 := (∑ q ∈ S0', Module.finrank K (Wbar q)) - R
  have hω_le_Omega : ωbig + ω0 ≤ decompOmega D := by
    have hUbig_le : Module.finrank K Ubig ≤ ∑ q ∈ Sbig, compUDim (D.Fcomp q) := by
      have hUbig_eq : Ubig = ⨆ q : {x // x ∈ Sbig}, compUImage (D.Fcomp q.1) := by
        simp [Ubig, decompUbig, Sbig, iSup_subtype]
      rw [hUbig_eq]
      have h1 : Module.finrank K ↥(⨆ q : {x // x ∈ Sbig}, compUImage (D.Fcomp q.1)) ≤
          ∑ q : {x // x ∈ Sbig}, compUDim (D.Fcomp q.1) :=
        finrank_iSup_le_sum (fun q : {x // x ∈ Sbig} => compUImage (D.Fcomp q.1))
      rw [Finset.sum_coe_sort Sbig (fun q => compUDim (D.Fcomp q))] at h1
      exact h1
    have hUbig_R : R + Module.finrank K Ubig = k * m := by
      have hq := Submodule.finrank_quotient_add_finrank Ubig
      simpa [R, Urem, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] using hq
    have hS0_sum : ∑ q ∈ S0', Module.finrank K (Wbar q) + ωbig = ∑ q ∈ S0, compUDim (D.Fcomp q) := by
      have hS0'_eq : ∑ q ∈ S0', Module.finrank K (Wbar q) = ∑ q ∈ S0, Module.finrank K (Wbar q) := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot => ?_
        have hWb : Wbar q = ⊥ := by
          by_contra hne
          exact hnot (Finset.mem_filter.mpr ⟨hq, hne⟩)
        rw [hWb]; exact finrank_bot K Urem
      rw [hS0'_eq, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => hWbar_dim q
    have hpart_sum : ∑ q ∈ S0, compUDim (D.Fcomp q) + ∑ q ∈ Sbig, compUDim (D.Fcomp q) =
        ∑ q : D.idx, compUDim (D.Fcomp q) := by
      have hdisj : Disjoint S0 Sbig := Finset.disjoint_filter.mpr fun _ _ h0 h1 => by omega
      have hunion : S0 ∪ Sbig = Finset.univ := by
        ext q; simp only [S0, Sbig, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        omega
      rw [← Finset.sum_union hdisj, hunion]
    have hOmega_def : decompOmega D = (∑ q : D.idx, compUDim (D.Fcomp q)) - k * m := rfl
    rw [hOmega_def]
    dsimp only [ωbig, ω0, R] at *
    omega
  -- Extract a basis of `Urem` from the disjoint union of bases of `Wbar q` (`q ∈ S0'`).
  let Bq : ∀ q : {x // x ∈ S0'}, Module.Basis (Fin (Module.finrank K (Wbar q.1))) K (Wbar q.1) :=
    fun q => Module.finBasis K (Wbar q.1)
  let Ix : Type := Σ q : {x // x ∈ S0'}, Fin (Module.finrank K (Wbar q.1))
  let vec : Ix → Urem := fun p => (Bq p.1 p.2).1
  have hvec_span : Submodule.span K (Set.range vec) = ⊤ := by
    rw [eq_top_iff, ← hspan_Urem, iSup_le_iff]
    intro q
    rw [iSup_le_iff]
    intro hq
    have hsub : (Submodule.span K (Set.range (Bq ⟨q, hq⟩))).map (Wbar q).subtype ≤
        Submodule.span K (Set.range vec) := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨⟨⟨q, hq⟩, i⟩, rfl⟩
    rw [(Bq ⟨q, hq⟩).span_eq, Submodule.map_top, Submodule.range_subtype] at hsub
    exact hsub
  obtain ⟨κ, a_idx, ha_inj, hIsub_span_raw, hIsub_li_raw⟩ := exists_linearIndependent' K vec
  let Isub : Set Ix := Set.range a_idx
  have hIsub_li : LinearIndependent K (fun p : Isub => vec p.1) := by
    let eκ : κ ≃ Isub := Equiv.ofBijective (fun i => ⟨a_idx i, ⟨i, rfl⟩⟩)
      ⟨fun i j h => ha_inj (congrArg Subtype.val h), fun ⟨_, i, hi⟩ => ⟨i, Subtype.ext hi⟩⟩
    have hcomp : (fun p : Isub => vec p.1) = (vec ∘ a_idx) ∘ eκ.symm := by
      ext ⟨x, i, rfl⟩
      have h1 : eκ.symm ⟨a_idx i, ⟨i, rfl⟩⟩ = i := eκ.symm_apply_apply i
      simp [h1]
    rw [hcomp]
    exact hIsub_li_raw.comp eκ.symm eκ.symm.injective
  have hIsub_span : Submodule.span K (Set.range (fun p : Isub => vec p.1)) = ⊤ := by
    have hrange : Set.range (fun p : Isub => vec p.1) = Set.range (vec ∘ a_idx) := by
      ext y
      constructor
      · rintro ⟨⟨_, i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨⟨a_idx i, ⟨i, rfl⟩⟩, rfl⟩
    rw [hrange, hIsub_span_raw, hvec_span]
  let IsubFin : Finset Ix := Isub.toFinset
  have hIsub_card : IsubFin.card = R := by
    have hbasis : Module.Basis Isub K Urem := Module.Basis.mk hIsub_li (by rw [hIsub_span])
    have hfin := Module.finrank_eq_card_basis hbasis
    simpa [R, IsubFin, Set.toFinset_card] using hfin.symm
  have hIx_card : Fintype.card Ix = ∑ q ∈ S0', Module.finrank K (Wbar q) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Finset.sum_coe_sort S0' (fun q => Module.finrank K (Wbar q))
  let leftFin : Finset Ix := Finset.univ \ IsubFin
  have hleft_card : leftFin.card = ω0 := by
    have hsub : IsubFin ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_univ, hIx_card, hIsub_card]
  -- Define `Tbad` and `Tgood`.
  let Tbad1 : Finset D.idx := leftFin.image (fun p => p.1.1)
  let Tbad2 : Finset D.idx :=
    S0'.filter (fun q => 1 ≤ Module.finrank K (compUImage (D.Fcomp q) ⊓ Ubig : Submodule K (Fin k × Fin m → K)))
  let Tbad : Finset D.idx := Tbad1 ∪ Tbad2
  let Tgood : Finset D.idx := S0' \ Tbad
  have hTbad_sub_S0 : Tbad ⊆ S0 := by
    intro q hq
    rcases Finset.mem_union.mp hq with h1 | h2
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp h1
      exact (Finset.mem_filter.mp p.1.2).1
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
  have hTbad_card : Tbad.card ≤ decompOmega D := by
    have h1 : Tbad1.card ≤ ω0 := by
      rw [← hleft_card]
      exact Finset.card_image_le
    have h2 : Tbad2.card ≤ ωbig := by
      have hsub : Tbad2 ⊆ S0 := fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      calc Tbad2.card = ∑ _q ∈ Tbad2, 1 := by simp
        _ ≤ ∑ q ∈ Tbad2, Module.finrank K (compUImage (D.Fcomp q) ⊓ Ubig : Submodule K (Fin k × Fin m → K)) :=
          Finset.sum_le_sum fun q hq => (Finset.mem_filter.mp hq).2
        _ ≤ ∑ q ∈ S0, Module.finrank K (compUImage (D.Fcomp q) ⊓ Ubig : Submodule K (Fin k × Fin m → K)) :=
          Finset.sum_le_sum_of_subset hsub
    have h3 : Tbad.card ≤ Tbad1.card + Tbad2.card := Finset.card_union_le _ _
    omega
  -- Define `Mbad := Ubig ⊔ ⨆ r ∈ Tbad, compUImage (D.Fcomp r)` and prove `W_q^U ≤ Mbad` for all `q ∈ Tgood`!
  let Mbad : Submodule K (Fin k × Fin m → K) := Ubig ⊔ ⨆ r ∈ Tbad, compUImage (D.Fcomp r)
  have hTgood_le_Mbad : ∀ q ∈ Tgood, compUImage (D.Fcomp q) ≤ Mbad := by
    intro q hq_good
    have hqS0' : q ∈ S0' := (Finset.mem_sdiff.mp hq_good).1
    have hq_not_bad : q ∉ Tbad := (Finset.mem_sdiff.mp hq_good).2
    have hqS0 : q ∈ S0 := (Finset.mem_filter.mp hqS0').1
    have hF3 : (D.Fcomp q).IsHomogeneous 3 :=
      (MvPolynomial.mem_homogeneousSubmodule 3 _).mp (D.Fcomp_homog q)
    -- `projU` restricted to `essentialSpace (D.Fcomp q)` is injective (since `Δ(W_q) = 0`)!
    have hprojU_inj_Eq : ∀ g ∈ essentialSpace (D.Fcomp q), projU g = 0 → g = 0 := by
      have hsurp0 : compSurplus (D.comp q) (D.Fcomp q) = 0 := (Finset.mem_filter.mp hqS0).2
      have hEq_fin : FiniteDimensional K (essentialSpace (D.Fcomp q)) :=
        FiniteDimensional.of_injective (Submodule.inclusion (essentialSpace_le_homog1 hF3))
          (Submodule.inclusion_injective _)
      have _ : FiniteDimensional K ↥(essentialSpace (D.Fcomp q) ⊔ Submodule.span K {linVec (D.pt q)}) := by
        have hle : essentialSpace (D.Fcomp q) ⊔ Submodule.span K {linVec (D.pt q)} ≤
            MvPolynomial.homogeneousSubmodule (VarIdx k m) K 1 := by
          apply sup_le (essentialSpace_le_homog1 hF3)
          rw [Submodule.span_singleton_le_iff_mem, MvPolynomial.mem_homogeneousSubmodule]
          exact linVec_isHomogeneous (D.pt q)
        exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
      have hEq_le : Module.finrank K (essentialSpace (D.Fcomp q)) ≤ schemeLen (D.comp q) :=
        le_trans (Submodule.finrank_mono le_sup_left) (finrank_essentialSpace_sup_pt_le D q)
      let fEq := projU.comp (essentialSpace (D.Fcomp q)).subtype
      have hrn := LinearMap.finrank_range_add_finrank_ker fEq
      have hrange : LinearMap.range fEq = compUImage (D.Fcomp q) := by
        ext u; simp [fEq, compUImage, LinearMap.mem_range, Submodule.mem_map]
      rw [hrange] at hrn
      have hlen_le := hbud.1 q
      have hker0 : Module.finrank K (LinearMap.ker fEq) = 0 := by
        unfold compSurplus compUDim at hsurp0 hlen_le; omega
      have hker_bot : LinearMap.ker fEq = ⊥ := Submodule.finrank_eq_zero.mp hker0
      intro g hg hg0
      have hmem : (⟨g, hg⟩ : essentialSpace (D.Fcomp q)) ∈ LinearMap.ker fEq := hg0
      rw [hker_bot] at hmem
      exact congrArg Subtype.val hmem
    -- Key: for `q ∈ Tgood`, `W_q^U ∩ (Ubig ⊔ ⨆ r ∈ Tgood.erase q, W_r^U) = ⊥`!
    -- Equivalently, `Wbar q` and `⨆ r ∈ Tgood.erase q, Wbar r` are disjoint in `Urem`,
    -- AND `W_q^U ∩ Ubig = ⊥`!
    have hdisj_Ubig : compUImage (D.Fcomp q) ⊓ Ubig = ⊥ := by
      have hnot2 : q ∉ Tbad2 := fun h => hq_not_bad (Finset.mem_union_right _ h)
      have h0 : Module.finrank K (compUImage (D.Fcomp q) ⊓ Ubig : Submodule K (Fin k × Fin m → K)) = 0 := by
        by_contra hne
        exact hnot2 (Finset.mem_filter.mpr ⟨hqS0', Nat.pos_of_ne_zero hne⟩)
      exact Submodule.finrank_eq_zero.mp h0
    have hTgood_in_Isub : ∀ r ∈ Tgood, ∀ hr : r ∈ S0',
        ∀ i : Fin (Module.finrank K (Wbar r)), (⟨⟨r, hr⟩, i⟩ : Ix) ∈ Isub := by
      intro r hr_good hr i
      by_contra hnot
      have hmem_left : (⟨⟨r, hr⟩, i⟩ : Ix) ∈ leftFin := by
        simp [leftFin, IsubFin, hnot]
      have hmem_bad1 : r ∈ Tbad1 := Finset.mem_image.mpr ⟨⟨⟨r, hr⟩, i⟩, hmem_left, rfl⟩
      exact (Finset.mem_sdiff.mp hr_good).2 (Finset.mem_union_left _ hmem_bad1)
    -- Therefore `Wbar q` and `WotherBar := ⨆ r ∈ Tgood.erase q, Wbar r` are disjoint in `Urem`!
    let WotherBar : Submodule K Urem := ⨆ r ∈ Tgood.erase q, Wbar r
    have hdisj_bar : Disjoint (Wbar q) WotherBar := by
      rw [Submodule.disjoint_def]
      intro y hyq hyo
      -- Express `y ∈ Wbar q` in `Bq ⟨q, hqS0'⟩` and `y ∈ WotherBar` in `Bq ⟨r, _⟩` for `r ∈ Tgood.erase q`!
      have hmem_span_q : y ∈ Submodule.span K (vec '' {p : Ix | p ∈ Isub ∧ p.1.1 = q}) := by
        have h1 : (⟨y, hyq⟩ : Wbar q) ∈ Submodule.span K (Set.range (Bq ⟨q, hqS0'⟩)) := by
          rw [(Bq ⟨q, hqS0'⟩).span_eq]; exact Submodule.mem_top
        have h2 : y ∈ (Submodule.span K (Set.range (Bq ⟨q, hqS0'⟩))).map (Wbar q).subtype :=
          ⟨⟨y, hyq⟩, h1, rfl⟩
        rw [Submodule.map_span] at h2
        refine Submodule.span_mono ?_ h2
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨⟨⟨q, hqS0'⟩, i⟩, ⟨hTgood_in_Isub q hq_good hqS0' i, rfl⟩, rfl⟩
      have hmem_span_o : y ∈ Submodule.span K (vec '' {p : Ix | p ∈ Isub ∧ p.1.1 ≠ q}) := by
        refine Submodule.iSup_induction' (p := fun r => ⨆ (_ : r ∈ Tgood.erase q), Wbar r)
          (motive := fun z _ => z ∈ Submodule.span K (vec '' {p : Ix | p ∈ Isub ∧ p.1.1 ≠ q}))
          (fun r z hz => by
            refine Submodule.iSup_induction' (p := fun (_ : r ∈ Tgood.erase q) => Wbar r)
              (motive := fun z _ => z ∈ Submodule.span K (vec '' {p : Ix | p ∈ Isub ∧ p.1.1 ≠ q}))
              (fun hr w hw => ?_) (Submodule.zero_mem _)
              (fun _ _ _ _ h1 h2 => Submodule.add_mem _ h1 h2) hz
            have hr_good : r ∈ Tgood := Finset.mem_of_mem_erase hr
            have hr_ne : r ≠ q := Finset.ne_of_mem_erase hr
            have hrS0' : r ∈ S0' := (Finset.mem_sdiff.mp hr_good).1
            have h1 : (⟨w, hw⟩ : Wbar r) ∈ Submodule.span K (Set.range (Bq ⟨r, hrS0'⟩)) := by
              rw [(Bq ⟨r, hrS0'⟩).span_eq]; exact Submodule.mem_top
            have h2 : w ∈ (Submodule.span K (Set.range (Bq ⟨r, hrS0'⟩))).map (Wbar r).subtype :=
              ⟨⟨w, hw⟩, h1, rfl⟩
            rw [Submodule.map_span] at h2
            refine Submodule.span_mono ?_ h2
            rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
            exact ⟨⟨⟨r, hrS0'⟩, i⟩, ⟨hTgood_in_Isub r hr_good hrS0' i, hr_ne⟩, rfl⟩)
          (Submodule.zero_mem _) (fun _ _ _ _ h1 h2 => Submodule.add_mem _ h1 h2) hyo
      -- Since `vec` is linearly independent on `Isub`, disjoint subsets of `Isub` span disjoint subspaces!
      let s1 : Set Isub := {p : Isub | p.1.1.1 = q}
      let s2 : Set Isub := {p : Isub | p.1.1.1 ≠ q}
      have hdisj_s : Disjoint s1 s2 := Set.disjoint_left.mpr fun _ h1 h2 => h2 h1
      have hli_disj := LinearIndependent.disjoint_span_image hIsub_li hdisj_s
      have hs1_eq : (fun p : Isub => vec p.1) '' s1 = vec '' {p : Ix | p ∈ Isub ∧ p.1.1 = q} := by
        ext z
        simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, s1]
        exact ⟨fun ⟨a, ha, h2, h3⟩ => ⟨a, ⟨ha, h2⟩, h3⟩, fun ⟨a, ⟨ha, h2⟩, h3⟩ => ⟨a, ha, h2, h3⟩⟩
      have hs2_eq : (fun p : Isub => vec p.1) '' s2 = vec '' {p : Ix | p ∈ Isub ∧ p.1.1 ≠ q} := by
        ext z
        simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, s2]
        exact ⟨fun ⟨a, ha, h2, h3⟩ => ⟨a, ⟨ha, h2⟩, h3⟩, fun ⟨a, ⟨ha, h2⟩, h3⟩ => ⟨a, ha, h2, h3⟩⟩
      rw [hs1_eq, hs2_eq] at hli_disj
      exact Submodule.disjoint_def.mp hli_disj y hmem_span_q hmem_span_o
    -- For ANY linear functional `φ : essentialSpace (D.Fcomp q) →ₗ[K] K`, construct `η : Fin k × Fin m → K`
    -- such that: (a) `η ∈ orthSub Ubig`, (b) `∀ r ∈ Tgood.erase q, η ∈ orthSub (compUImage (D.Fcomp r))`,
    -- and (c) `∀ g ∈ essentialSpace (D.Fcomp q), dotProduct η (projU g) = φ g`!
    have hex_eta : ∀ (a : VarIdx k m), ∃ η : Fin k × Fin m → K,
        η ∈ orthSub Ubig ∧
        (∀ r ∈ Tgood.erase q, ∀ u ∈ compUImage (D.Fcomp r), dotProduct η u = 0) ∧
        apolarAct (MvPolynomial.X a - linU η) (D.Fcomp q) = 0 := by
      intro a
      -- Define linear functional `ψ : Wbar q →ₗ[K] K` via `πrem ∘ projU : essentialSpace (D.Fcomp q) ≃ₗ[K] Wbar q`!
      let fEqBar : essentialSpace (D.Fcomp q) →ₗ[K] Wbar q :=
        { toFun := fun g => ⟨πrem (projU g.1), Submodule.mem_map_of_mem (Submodule.mem_map_of_mem g.2)⟩
          map_add' := fun _ _ => by apply Subtype.ext; simp
          map_smul' := fun _ _ => by apply Subtype.ext; simp }
      have hfEqBar_bij : Function.Bijective fEqBar := by
        refine ⟨?_, ?_⟩
        · rw [injective_iff_map_eq_zero]
          intro ⟨g, hg⟩ hg0
          apply Subtype.ext
          have hmem_Ubig : projU g ∈ Ubig :=
            (Submodule.Quotient.mk_eq_zero Ubig).mp (congrArg Subtype.val hg0)
          have hmem_inf : projU g ∈ compUImage (D.Fcomp q) ⊓ Ubig :=
            ⟨Submodule.mem_map_of_mem hg, hmem_Ubig⟩
          rw [hdisj_Ubig] at hmem_inf
          exact hprojU_inj_Eq g hg hmem_inf
        · rintro ⟨_, ⟨u, ⟨g, hg, rfl⟩, rfl⟩⟩
          exact ⟨⟨g, hg⟩, rfl⟩
      let eEqBar : essentialSpace (D.Fcomp q) ≃ₗ[K] Wbar q := LinearEquiv.ofBijective fEqBar hfEqBar_bij
      -- Functional on `essentialSpace (D.Fcomp q)` given by `g ↦ constantCoeff (apolarAct (X a) g)`
      let φa : essentialSpace (D.Fcomp q) →ₗ[K] K :=
        { toFun := fun g => MvPolynomial.constantCoeff (apolarAct (MvPolynomial.X a) g.1)
          map_add' := fun _ _ => by simp [apolarAct_add_right]
          map_smul' := fun c g => by simp [apolarAct_smul_right, MvPolynomial.constantCoeff_smul] }
      let ψbar : Wbar q →ₗ[K] K := φa.comp eEqBar.symm.toLinearMap
      -- Extend `ψbar` to `Wbar q ⊔ WotherBar` (zero on `WotherBar`) and then to all of `Urem`!
      let Ssum : Submodule K Urem := Wbar q ⊔ WotherBar
      obtain ⟨Csub, hCsub⟩ := Submodule.exists_isCompl Ssum
      -- Projection `Ssum →ₗ[K] Wbar q` along `WotherBar` using `hdisj_bar`:
      let fProd : (Wbar q × WotherBar) →ₗ[K] Ssum :=
        { toFun := fun p => ⟨p.1.1 + p.2.1, Submodule.add_mem_sup p.1.2 p.2.2⟩
          map_add' := fun _ _ => by apply Subtype.ext; simp [add_assoc, add_left_comm]
          map_smul' := fun _ _ => by apply Subtype.ext; simp [smul_add] }
      let eProd : (Wbar q × WotherBar) ≃ₗ[K] Ssum :=
        LinearEquiv.ofBijective fProd
          ⟨fun ⟨x1, y1⟩ ⟨x2, y2⟩ h => by
              have hval : x1.1 + y1.1 = x2.1 + y2.1 := congrArg Subtype.val h
              have hdiff : x1.1 - x2.1 = y2.1 - y1.1 :=
                sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm y2.1, ← hval])
              have hmem1 : x1.1 - x2.1 ∈ Wbar q := Submodule.sub_mem _ x1.2 x2.2
              have hmem2 : x1.1 - x2.1 ∈ WotherBar := hdiff ▸ Submodule.sub_mem _ y2.2 y1.2
              have hx0 : x1.1 - x2.1 = 0 := Submodule.disjoint_def.mp hdisj_bar _ hmem1 hmem2
              have hy0 : y2.1 - y1.1 = 0 := hdiff.symm.trans hx0
              exact Prod.ext (Subtype.ext (sub_eq_zero.mp hx0)) (Subtype.ext (sub_eq_zero.mp hy0).symm),
            fun ⟨z, hz⟩ => by
              obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
              exact ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, rfl⟩⟩
      let ψfull : Urem →ₗ[K] K :=
        (ψbar.comp (LinearMap.fst K (Wbar q) WotherBar)).comp
          (eProd.symm.toLinearMap.comp (Submodule.projectionOnto Ssum Csub hCsub))
      let ψU : (Fin k × Fin m → K) →ₗ[K] K := ψfull.comp πrem
      let η : Fin k × Fin m → K := fun p => ψU (Pi.single p 1)
      have hη_dot : ∀ u : Fin k × Fin m → K, dotProduct η u = ψU u := fun u => by
        have hu_eq : u = ∑ p : Fin k × Fin m, u p • Pi.single p (1 : K) := by
          ext p'; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hu_eq]
        rw [map_sum]
        simp only [map_smul, smul_eq_mul, dotProduct, η]
        exact Finset.sum_congr rfl fun p _ => mul_comm _ _
      refine ⟨η, ?_, ?_, ?_⟩
      · intro u hu
        rw [hη_dot]
        change ψfull (πrem u) = 0
        have hu0 : πrem u = 0 := (Submodule.Quotient.mk_eq_zero Ubig).mpr hu
        rw [hu0, map_zero]
      · intro r hr u hu
        rw [hη_dot]
        change ψfull (πrem u) = 0
        have hmem_o : πrem u ∈ WotherBar :=
          Submodule.mem_iSup_of_mem r (Submodule.mem_iSup_of_mem hr (Submodule.mem_map_of_mem hu))
        have hmem_S : πrem u ∈ Ssum := Submodule.mem_sup_right hmem_o
        have hproj : Submodule.projectionOnto Ssum Csub hCsub (πrem u) = ⟨πrem u, hmem_S⟩ :=
          Submodule.projectionOnto_apply_left hCsub ⟨πrem u, hmem_S⟩
        have heq_eProd : eProd (0, ⟨πrem u, hmem_o⟩) = ⟨πrem u, hmem_S⟩ :=
          Subtype.ext (zero_add (πrem u))
        have hsymm : eProd.symm ⟨πrem u, hmem_S⟩ = (0, ⟨πrem u, hmem_o⟩) := by
          rw [← heq_eProd, LinearEquiv.symm_apply_apply]
        change ψbar (eProd.symm (Submodule.projectionOnto Ssum Csub hCsub (πrem u))).1 = 0
        rw [hproj, hsymm]
        exact map_zero ψbar
      · have hhom1 : (MvPolynomial.X a - linU η).IsHomogeneous 1 :=
          (MvPolynomial.isHomogeneous_X K a).sub (linU_isHomogeneous η)
        rw [apolarAct_linear_eq_zero_iff_essentialSpace hF3 hhom1]
        intro g hg
        have hg1 : g.IsHomogeneous 1 :=
          (MvPolynomial.mem_homogeneousSubmodule 1 g).mp (essentialSpace_le_homog1 hF3 hg)
        rw [apolarAct_sub_left, sub_eq_zero, apolarAct_linU_of_isHomogeneous_one η hg1,
          apolarAct_eq_C_constantCoeff (MvPolynomial.isHomogeneous_X K a) hg1]
        congr 1
        rw [hη_dot]
        change φa ⟨g, hg⟩ = ψbar (eProd.symm (Submodule.projectionOnto Ssum Csub hCsub (πrem (projU g)))).1
        have hmem_q : πrem (projU g) ∈ Wbar q :=
          Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hg)
        have hmem_S : πrem (projU g) ∈ Ssum := Submodule.mem_sup_left hmem_q
        have hproj : Submodule.projectionOnto Ssum Csub hCsub (πrem (projU g)) = ⟨πrem (projU g), hmem_S⟩ :=
          Submodule.projectionOnto_apply_left hCsub ⟨πrem (projU g), hmem_S⟩
        have heq_eProd : eProd (⟨πrem (projU g), hmem_q⟩, 0) = ⟨πrem (projU g), hmem_S⟩ :=
          Subtype.ext (add_zero (πrem (projU g)))
        have hsymm : eProd.symm ⟨πrem (projU g), hmem_S⟩ = (⟨πrem (projU g), hmem_q⟩, 0) := by
          rw [← heq_eProd, LinearEquiv.symm_apply_apply]
        have heq_bar : eEqBar ⟨g, hg⟩ = ⟨πrem (projU g), hmem_q⟩ := rfl
        rw [hproj, hsymm]
        change φa ⟨g, hg⟩ = φa (eEqBar.symm ⟨πrem (projU g), hmem_q⟩)
        rw [← heq_bar, LinearEquiv.symm_apply_apply]
    -- Now prove `compUImage (D.Fcomp q) ≤ Mbad` by showing `orthSub Mbad ≤ orthSub (compUImage (D.Fcomp q))`!
    rw [← orthSub_orthSub Mbad]
    intro u hu ξ hξ
    rw [dotProduct_comm]
    suffices h0 : apolarAct (linU ξ) (D.Fcomp q) = 0 by
      exact (apolarAct_linU_eq_zero_iff_compUImage hF3 ξ).mp h0 u hu
    have hdeg2 : (apolarAct (linU ξ) (D.Fcomp q)).IsHomogeneous 2 :=
      apolarAct_isHomogeneous (linU_isHomogeneous ξ) hF3
    apply apolarAct_eq_zero_of_all_deg_eq_zero hdeg2
    intro g hg
    -- Show `apolarAct g (apolarAct (linU ξ) (D.Fcomp q)) = 0` for every degree-2 monomial `X a * X b`!
    rw [g.as_sum, apolarAct_sum_left]
    refine Finset.sum_eq_zero fun α hα => ?_
    have hα2 : ∑ a : VarIdx k m, α a = 2 := by
      rw [← finsupp_weight_one_eq_sum]; exact hg (MvPolynomial.mem_support_iff.mp hα)
    have hex_ab : ∃ a b : VarIdx k m, α = Finsupp.single a 1 + Finsupp.single b 1 := by
      have hpos : ∃ a ∈ (Finset.univ : Finset (VarIdx k m)), 0 < α a := by
        by_contra hno
        have h0 : ∑ a, α a = 0 := Finset.sum_eq_zero fun a _ => by
          by_contra ha; exact hno ⟨a, Finset.mem_univ a, Nat.pos_of_ne_zero ha⟩
        omega
      obtain ⟨a, _, ha⟩ := hpos
      let β : VarIdx k m →₀ ℕ := α - Finsupp.single a 1
      have hα_eq : α = Finsupp.single a 1 + β := by
        ext x; by_cases hxa : x = a
        · subst hxa; simp [β]; omega
        · simp [β, Finsupp.single_eq_of_ne hxa]
      have hβ1 : ∑ x, β x = 1 := by
        have hsum : ∑ x, α x = ∑ x, (Finsupp.single a 1 : VarIdx k m →₀ ℕ) x + ∑ x, β x := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => by rw [hα_eq]; rfl
        have h1 : ∑ x, (Finsupp.single a 1 : VarIdx k m →₀ ℕ) x = 1 := by simp
        omega
      have hpos_b : ∃ b ∈ (Finset.univ : Finset (VarIdx k m)), 0 < β b := by
        by_contra hno
        have h0 : ∑ x, β x = 0 := Finset.sum_eq_zero fun x _ => by
          by_contra hx; exact hno ⟨x, Finset.mem_univ x, Nat.pos_of_ne_zero hx⟩
        omega
      obtain ⟨b, _, hb⟩ := hpos_b
      refine ⟨a, b, ?_⟩
      rw [hα_eq]
      congr 1
      ext x
      by_cases hxb : x = b
      · subst hxb
        have hle : β x ≤ ∑ y, β y := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
        simp only [Finsupp.single_eq_same]; omega
      · have hle : β b + β x ≤ ∑ y, β y :=
          Finset.add_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b) (Finset.mem_univ x) (Ne.symm hxb)
        rw [Finsupp.single_eq_of_ne hxb]; omega
    obtain ⟨a, b, rfl⟩ := hex_ab
    have hmon : MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b 1)
          (g.coeff (Finsupp.single a 1 + Finsupp.single b 1)) =
        (g.coeff (Finsupp.single a 1 + Finsupp.single b 1)) • (MvPolynomial.X a * MvPolynomial.X b) := by
      simp [MvPolynomial.X, MvPolynomial.smul_monomial]
    rw [hmon, apolarAct_smul_left]
    suffices hab0 : apolarAct (MvPolynomial.X a * MvPolynomial.X b) (apolarAct (linU ξ) (D.Fcomp q)) = 0 by
      rw [hab0, smul_zero]
    obtain ⟨η, hη_Ubig, hη_other, hη_eq⟩ := hex_eta a
    obtain ⟨ζ, hζ_Ubig, hζ_other, hζ_eq⟩ := hex_eta b
    -- Replace `X a` by `linU η` and `X b` by `linU ζ` on `D.Fcomp q`!
    have hstep1 : apolarAct (MvPolynomial.X a) (D.Fcomp q) = apolarAct (linU η) (D.Fcomp q) :=
      sub_eq_zero.mp (by rw [← apolarAct_sub_left]; exact hη_eq)
    have hstep2 : apolarAct (MvPolynomial.X b) (D.Fcomp q) = apolarAct (linU ζ) (D.Fcomp q) :=
      sub_eq_zero.mp (by rw [← apolarAct_sub_left]; exact hζ_eq)
    have hrew : apolarAct (MvPolynomial.X a * MvPolynomial.X b) (apolarAct (linU ξ) (D.Fcomp q)) =
        apolarAct (linU ξ * linU η * linU ζ) (D.Fcomp q) := by
      rw [← apolarAct_mul, show MvPolynomial.X a * MvPolynomial.X b * linU ξ =
          (MvPolynomial.X b * linU ξ) * MvPolynomial.X a by ring, apolarAct_mul, hstep1,
        ← apolarAct_mul, show MvPolynomial.X b * linU ξ * linU η =
          (linU ξ * linU η) * MvPolynomial.X b by ring, apolarAct_mul, hstep2, ← apolarAct_mul]
    rw [hrew]
    -- Every other `r ≠ q` is annihilated by `linU ξ * linU η * linU ζ`!
    have hsum_zero : ∑ r : D.idx, apolarAct (linU ξ * linU η * linU ζ) (D.Fcomp r) = 0 := by
      rw [← apolarAct_sum_right, D.Fcomp_sum]
      exact apolarAct_linU_linU_linU_formF3 L ξ η ζ
    have hother_zero : ∀ r : D.idx, r ≠ q → apolarAct (linU ξ * linU η * linU ζ) (D.Fcomp r) = 0 := by
      intro r hrq
      have hFr3 : (D.Fcomp r).IsHomogeneous 3 :=
        (MvPolynomial.mem_homogeneousSubmodule 3 _).mp (D.Fcomp_homog r)
      by_cases hr_big : 1 ≤ compSurplus (D.comp r) (D.Fcomp r)
      · -- `ξ ∈ orthSub Ubig` kills `D.Fcomp r`
        rw [show linU ξ * linU η * linU ζ = (linU η * linU ζ) * linU ξ by ring, apolarAct_mul]
        have h0 : apolarAct (linU ξ) (D.Fcomp r) = 0 := by
          rw [apolarAct_linU_eq_zero_iff_compUImage hFr3]
          intro w hw
          exact hξ w (Submodule.mem_sup_left (Submodule.mem_iSup_of_mem r (Submodule.mem_iSup_of_mem hr_big hw)))
        rw [h0, apolarAct_zero_right]
      · have hrS0 : r ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ r, by omega⟩
        by_cases hrWb : Wbar r = ⊥
        · -- `compUImage (D.Fcomp r) ≤ Ubig`, so `ξ` kills `D.Fcomp r`
          rw [show linU ξ * linU η * linU ζ = (linU η * linU ζ) * linU ξ by ring, apolarAct_mul]
          have h0 : apolarAct (linU ξ) (D.Fcomp r) = 0 := by
            rw [apolarAct_linU_eq_zero_iff_compUImage hFr3]
            intro w hw
            have hw0 : πrem w = 0 := by
              have : πrem w ∈ (⊥ : Submodule K Urem) := hrWb ▸ Submodule.mem_map_of_mem hw
              exact this
            exact hξ w (Submodule.mem_sup_left ((Submodule.Quotient.mk_eq_zero Ubig).mp hw0))
          rw [h0, apolarAct_zero_right]
        · have hrS0' : r ∈ S0' := Finset.mem_filter.mpr ⟨hrS0, hrWb⟩
          by_cases hr_bad : r ∈ Tbad
          · -- `compUImage (D.Fcomp r) ≤ Mbad`, so `ξ` kills `D.Fcomp r`
            rw [show linU ξ * linU η * linU ζ = (linU η * linU ζ) * linU ξ by ring, apolarAct_mul]
            have h0 : apolarAct (linU ξ) (D.Fcomp r) = 0 := by
              rw [apolarAct_linU_eq_zero_iff_compUImage hFr3]
              intro w hw
              exact hξ w (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem r (Submodule.mem_iSup_of_mem hr_bad hw)))
            rw [h0, apolarAct_zero_right]
          · -- `r ∈ Tgood.erase q`, so `η` kills `D.Fcomp r`!
            have hr_good : r ∈ Tgood.erase q :=
              Finset.mem_erase.mpr ⟨hrq, Finset.mem_sdiff.mpr ⟨hrS0', hr_bad⟩⟩
            rw [show linU ξ * linU η * linU ζ = (linU ξ * linU ζ) * linU η by ring, apolarAct_mul]
            have h0 : apolarAct (linU η) (D.Fcomp r) = 0 := by
              rw [apolarAct_linU_eq_zero_iff_compUImage hFr3]
              exact hη_other r hr_good
            rw [h0, apolarAct_zero_right]
    rw [Finset.sum_eq_single q (fun r _ hrq => hother_zero r hrq) (fun h => (h (Finset.mem_univ q)).elim)] at hsum_zero
    exact hsum_zero
  -- Therefore `Mbad = ⊤`, so `Urem = Mbad.map πrem = ⨆ r ∈ Tbad, Wbar r`!
  have hMbad_top : Mbad = ⊤ := by
    rw [eq_top_iff, ← hbud.2.2.1, iSup_le_iff]
    intro q
    by_cases hsurp : 1 ≤ compSurplus (D.comp q) (D.Fcomp q)
    · exact le_trans (le_iSup₂_of_le q hsurp le_rfl) le_sup_left
    · have hqS0 : q ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ q, by omega⟩
      by_cases hWb : Wbar q = ⊥
      · intro u hu
        have hu0 : πrem u = 0 := by
          have : πrem u ∈ (⊥ : Submodule K Urem) := hWb ▸ Submodule.mem_map_of_mem hu
          exact this
        exact Submodule.mem_sup_left ((Submodule.Quotient.mk_eq_zero Ubig).mp hu0)
      · have hqS0' : q ∈ S0' := Finset.mem_filter.mpr ⟨hqS0, hWb⟩
        by_cases hbad : q ∈ Tbad
        · exact le_trans (le_iSup₂_of_le q hbad le_rfl) le_sup_right
        · exact hTgood_le_Mbad q (Finset.mem_sdiff.mpr ⟨hqS0', hbad⟩)
  have hUrem_eq_bad : (⨆ r : {x // x ∈ Tbad}, Wbar r.1) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective Ubig y
    have hu : u ∈ Mbad := hMbad_top ▸ Submodule.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hu
    have ha0 : πrem a = 0 := (Submodule.Quotient.mk_eq_zero Ubig).mpr ha
    change πrem (a + b) ∈ ⨆ r : {x // x ∈ Tbad}, Wbar r.1
    rw [map_add, ha0, zero_add]
    refine Submodule.iSup_induction' (p := fun r => ⨆ (_ : r ∈ Tbad), compUImage (D.Fcomp r))
      (motive := fun b _ => πrem b ∈ ⨆ r : {x // x ∈ Tbad}, Wbar r.1)
      (fun r w hw => by
        refine Submodule.iSup_induction' (p := fun (_ : r ∈ Tbad) => compUImage (D.Fcomp r))
          (motive := fun w _ => πrem w ∈ ⨆ r : {x // x ∈ Tbad}, Wbar r.1)
          (fun hr z hz => Submodule.mem_iSup_of_mem ⟨r, hr⟩ (Submodule.mem_map_of_mem hz))
          (by simp) (fun _ _ _ _ h1 h2 => by rw [map_add]; exact Submodule.add_mem _ h1 h2) hw)
      (by simp) (fun _ _ _ _ h1 h2 => by rw [map_add]; exact Submodule.add_mem _ h1 h2) hb
  calc Module.finrank K Urem
      = Module.finrank K ↥(⨆ r : {x // x ∈ Tbad}, Wbar r.1) := by rw [hUrem_eq_bad, finrank_top]
    _ ≤ ∑ r : {x // x ∈ Tbad}, Module.finrank K (Wbar r.1) :=
        finrank_iSup_le_sum (fun r : {x // x ∈ Tbad} => Wbar r.1)
    _ = ∑ r ∈ Tbad, Module.finrank K (Wbar r) :=
        Finset.sum_coe_sort Tbad (fun r => Module.finrank K (Wbar r))
    _ ≤ ∑ r ∈ Tbad, compUDim (D.Fcomp r) :=
        Finset.sum_le_sum fun r _ => by have := hWbar_dim r; omega
    _ ≤ ∑ _r ∈ Tbad, (2 * decompOmega D + 5) :=
        Finset.sum_le_sum fun r hr => hS0_dim r (hTbad_sub_S0 hr)
    _ = Tbad.card * (2 * decompOmega D + 5) := by simp
    _ ≤ decompOmega D * (2 * decompOmega D + 5) := Nat.mul_le_mul_right _ hTbad_card
    _ = 2 * decompOmega D ^ 2 + 5 * decompOmega D := by ring

/-! ### 8. Proof of Lemma 3.5 (`lem_3_5_online_impl`) -/

theorem lem_3_5_online_impl [CharZero K] [IsAlgClosed K]
    {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {L : Fin k → Fin 2 → K} (hL : PairwiseNonProp L)
    (D : CubicDecomp K m L) (q : D.idx) (hon : OnLine (D.pt q)) :
    ((∀ s : Fin k, ∀ c : K, D.pt q ≠ c • pointVec (L s)) →
      compUDim (D.Fcomp q) + k ≤
        k * compSurplus (D.comp q) (D.Fcomp q) + (k + 1) * decompOmega D) ∧
    ((∃ s : Fin k, ∃ c : K, c ≠ 0 ∧ D.pt q = c • pointVec (L s)) →
      compUDim (D.Fcomp q) + (k - 1) ≤
        m + (k - 1) * compSurplus (D.comp q) (D.Fcomp q) + k * decompOmega D) := by
  classical
  have hbud := lem_3_1_budget_impl hk hm hL D
  have hle_len : compUDim (D.Fcomp q) ≤ schemeLen (D.comp q) := hbud.1 q
  have hsurp_pos : 1 ≤ compSurplus (D.comp q) (D.Fcomp q) := hbud.2.1 q hon
  have hpriv_dim : compUDim (D.Fcomp q) - decompOmega D ≤ Module.finrank K (privateAnn D q) :=
    (hbud.2.2.2.2.2 q).1
  have hpriv_act : ∀ ξ ∈ privateAnn D q,
      apolarAct (linU ξ) (D.Fcomp q) = apolarAct (linU ξ) (formF (m := m) 3 L) :=
    (hbud.2.2.2.2.2 q).2
  -- Extract `p_q := (D.pt q (Sum.inl 0), D.pt q (Sum.inl 1)) ≠ 0` and dual pair `(y₀_P, yM_P)`.
  let pq : Fin 2 → K := fun a => D.pt q (Sum.inl a)
  have hpq_ne : pq ≠ 0 := by
    intro h0
    apply D.pt_nonprop.1 q
    funext idx
    cases idx with
    | inl a => exact congrFun h0 a
    | inr p => exact hon p
  have hex_y0P : ∃ y0P : Fin 2 → K, y0P 0 * pq 0 + y0P 1 * pq 1 = 1 := by
    by_cases h0 : pq 0 ≠ 0
    · exact ⟨![(pq 0)⁻¹, 0], by simp [inv_mul_cancel₀ h0]⟩
    · push Not at h0
      have h1 : pq 1 ≠ 0 := fun h1 => hpq_ne (by funext i; fin_cases i <;> assumption)
      exact ⟨![0, (pq 1)⁻¹], by simp [inv_mul_cancel₀ h1]⟩
  obtain ⟨y0P, hy0P⟩ := hex_y0P
  let yMP : Fin 2 → K := ![pq 1, -pq 0]
  let y₀ : MvPolynomial (VarIdx k m) K := linP y0P
  let yM : MvPolynomial (VarIdx k m) K := linP yMP
  have hy₀_hom : y₀.IsHomogeneous 1 := linP_isHomogeneous y0P
  have hy₀_ev : MvPolynomial.eval (D.pt q) y₀ = 1 := by
    rw [eval_linP]; exact hy0P
  have hyM_ev : MvPolynomial.eval (D.pt q) yM = 0 := by
    rw [eval_linP]; simp [yMP, pq]; ring
  have hnzd := localScheme_nzd (D.comp_local q) hy₀_hom hy₀_ev
  obtain ⟨hlocA, hfinA, hmA_iff, hmA_fin, _⟩ := localScheme_isLocalRing (D.comp_local q) hy₀_hom hy₀_ev
  let J := D.comp q ⊔ Ideal.span ({y₀ - 1} : Set (MvPolynomial (VarIdx k m) K))
  let A := MvPolynomial (VarIdx k m) K ⧸ J
  let _ := hlocA
  have _ : FiniteDimensional K A :=
    Module.finite_of_finrank_pos (hfinA.symm ▸ (schemeLen_pos (D.comp_local q).1).1)
  have hF3 : (D.Fcomp q).IsHomogeneous 3 :=
    (MvPolynomial.mem_homogeneousSubmodule 3 _).mp (D.Fcomp_homog q)
  obtain ⟨Λ, hΛ⟩ := exists_local_duality_functional (D.comp_local q).1 hy₀_hom hnzd hF3 (D.Fcomp_apolar q)
  let mA : Submodule K A := (IsLocalRing.maximalIdeal A).restrictScalars K
  have hmA_fin' : Module.finrank K mA + 1 = schemeLen (D.comp q) := hmA_fin
  let y : A := Ideal.Quotient.mk J yM
  have hy_mA : y ∈ IsLocalRing.maximalIdeal A := (hmA_iff yM).mpr hyM_ev
  let α : Fin k → K := fun r => y0P 0 * L r 0 + y0P 1 * L r 1
  let β : Fin k → K := fun r => yMP 0 * L r 0 + yMP 1 * L r 1
  have hαβ_ne : ∀ r : Fin k, α r ≠ 0 ∨ β r ≠ 0 := by
    intro r
    by_contra hboth
    have hα0 : α r = 0 := by tauto
    have hβ0 : β r = 0 := by tauto
    apply hL.1 r
    funext i
    have hLr0 : L r 0 = 0 := by
      have h1 : (y0P 0 * pq 0 + y0P 1 * pq 1) * L r 0 =
          pq 0 * α r + y0P 1 * β r := by
        simp only [α, β, yMP, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      rw [hy0P, one_mul, hα0, hβ0] at h1; simpa using h1
    have hLr1 : L r 1 = 0 := by
      have h1 : (y0P 0 * pq 0 + y0P 1 * pq 1) * L r 1 =
          pq 1 * α r - y0P 0 * β r := by
        simp only [α, β, yMP, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      rw [hy0P, one_mul, hα0, hβ0] at h1; simpa using h1
    fin_cases i
    · exact hLr0
    · exact hLr1
  -- Exact pairing formulas on `K := privateAnn D q`!
  have hpair0 : ∀ ξ ∈ privateAnn D q, ∀ η : Fin k × Fin m → K,
      Λ (Ideal.Quotient.mk J (linU ξ) * Ideal.Quotient.mk J (linU η)) =
        ∑ p : Fin k × Fin m, 2 * α p.1 * (ξ p * η p) := by
    intro ξ hξ η
    rw [← map_mul]
    have h2 : (linU ξ * linU η).IsHomogeneous 2 :=
      (linU_isHomogeneous ξ).mul (linU_isHomogeneous η)
    have hΛ2 := hΛ 2 (by norm_num) _ h2
    simp only [Nat.reduceSub, pow_one] at hΛ2
    rw [hΛ2]
    have hact : apolarAct (y₀ * (linU ξ * linU η)) (D.Fcomp q) =
        apolarAct (linP y0P * linU ξ * linU η) (formF (m := m) 3 L) := by
      rw [show y₀ * (linU ξ * linU η) = (linP y0P * linU η) * linU ξ by dsimp only [y₀]; ring,
        apolarAct_mul, hpriv_act ξ hξ, ← apolarAct_mul]
      congr 1; ring
    rw [hact, constantCoeff_apolarAct_linP_linU_linU_formF3]
  have hpair1 : ∀ ξ ∈ privateAnn D q, ∀ η : Fin k × Fin m → K,
      Λ (y * Ideal.Quotient.mk J (linU ξ) * Ideal.Quotient.mk J (linU η)) =
        ∑ p : Fin k × Fin m, 2 * β p.1 * (ξ p * η p) := by
    intro ξ hξ η
    rw [← map_mul, ← map_mul]
    have h3 : (yM * linU ξ * linU η).IsHomogeneous 3 :=
      ((linP_isHomogeneous yMP).mul (linU_isHomogeneous ξ)).mul (linU_isHomogeneous η)
    have hΛ3 := hΛ 3 le_rfl _ h3
    simp only [Nat.sub_self, pow_zero, one_mul] at hΛ3
    rw [hΛ3]
    have hact : apolarAct (yM * linU ξ * linU η) (D.Fcomp q) =
        apolarAct (linP yMP * linU ξ * linU η) (formF (m := m) 3 L) := by
      rw [show yM * linU ξ * linU η = (linP yMP * linU η) * linU ξ by dsimp only [yM]; ring,
        apolarAct_mul, hpriv_act ξ hξ, ← apolarAct_mul]
    rw [hact, constantCoeff_apolarAct_linP_linU_linU_formF3]
  -- `T : privateAnn D q →ₗ[K] mA` (`ξ ↦ mk (linU ξ)`) is INJECTIVE!
  let T : privateAnn D q →ₗ[K] mA :=
    { toFun := fun ξ => ⟨Ideal.Quotient.mk J (linU ξ.1), (hmA_iff _).mpr (by
        rw [eval_linU]; exact Finset.sum_eq_zero fun p _ => by simp [hon p])⟩
      map_add' := fun ξ1 ξ2 => by
        apply Subtype.ext
        change Ideal.Quotient.mk J (linU (ξ1.1 + ξ2.1)) =
          Ideal.Quotient.mk J (linU ξ1.1) + Ideal.Quotient.mk J (linU ξ2.1)
        rw [linU_add, map_add]
      map_smul' := fun c ξ => by
        apply Subtype.ext
        change Ideal.Quotient.mk J (linU (c • ξ.1)) = c • Ideal.Quotient.mk J (linU ξ.1)
        rw [linU_smul, ← MvPolynomial.smul_eq_C_mul]
        exact map_smul (Ideal.Quotient.mkₐ K J) c _ }
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro ξ hξ
    have hmk0 : Ideal.Quotient.mk J (linU ξ.1) = 0 := congrArg Subtype.val hξ
    apply Subtype.ext
    funext p
    have h0 := hpair0 ξ.1 ξ.2 (Pi.single p 1)
    have h1 := hpair1 ξ.1 ξ.2 (Pi.single p 1)
    rw [hmk0, zero_mul, map_zero] at h0
    rw [hmk0, mul_zero, zero_mul, map_zero] at h1
    rw [Finset.sum_eq_single p (fun p' _ hp' => by simp [Pi.single_eq_of_ne hp'])
      (fun h => (h (Finset.mem_univ p)).elim)] at h0 h1
    simp only [Pi.single_eq_same, mul_one] at h0 h1
    rcases hαβ_ne p.1 with hα | hβ
    · exact (mul_eq_zero.mp h0.symm).resolve_left (mul_ne_zero two_ne_zero hα)
    · exact (mul_eq_zero.mp h1.symm).resolve_left (mul_ne_zero two_ne_zero hβ)
  -- Block projection `πBlock r : privateAnn D q →ₗ[K] (Fin m → K)`.
  let πBlock : Fin k → (privateAnn D q →ₗ[K] (Fin m → K)) := fun r =>
    { toFun := fun ξ i => ξ.1 (r, i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- Core unit-automorphism lemma for ANY block `r_*` with `β r_* ≠ 0`:
  -- `schemeLen (D.comp q) ≥ 1 + finrank (range (πBlock r_*)) + finrank (privateAnn D q)`.
  have hunit_bound : ∀ r_s : Fin k, β r_s ≠ 0 →
      1 + Module.finrank K (LinearMap.range (πBlock r_s)) + Module.finrank K (privateAnn D q) ≤
        schemeLen (D.comp q) := by
    intro r_s hβne
    let Φ : mA →ₗ[K] (Fin m → K) :=
      { toFun := fun a i => Λ (a.1 * Ideal.Quotient.mk J (MvPolynomial.X (Sum.inr (r_s, i))))
        map_add' := fun a1 a2 => by ext i; simp [add_mul]
        map_smul' := fun c a => by
          ext i
          change Λ ((c • a.1) * Ideal.Quotient.mk J _) = c * _
          rw [smul_mul_assoc, map_smul, smul_eq_mul] }
    -- Lower bound on `finrank (range Φ)`: `range (Φ ∘ (y * T))` has same finrank as `range (πBlock r_s)`!
    let yT : privateAnn D q →ₗ[K] mA :=
      { toFun := fun ξ => ⟨y * (T ξ).1, (IsLocalRing.maximalIdeal A).mul_mem_left y (T ξ).2⟩
        map_add' := fun _ _ => by apply Subtype.ext; simp [mul_add]
        map_smul' := fun c ξ => by
          apply Subtype.ext
          change y * (T (c • ξ)).1 = c • (y * (T ξ).1)
          rw [map_smul]
          change y * (c • (T ξ).1) = c • (y * (T ξ).1)
          rw [mul_smul_comm] }
    have hΦyT : Φ.comp yT = (2 * β r_s) • πBlock r_s := by
      ext ξ i
      change Λ (y * Ideal.Quotient.mk J (linU ξ.1) * Ideal.Quotient.mk J (MvPolynomial.X (Sum.inr (r_s, i)))) =
        (2 * β r_s) * ξ.1 (r_s, i)
      rw [← linU_single (r_s, i), hpair1 ξ.1 ξ.2 (Pi.single (r_s, i) 1)]
      rw [Finset.sum_eq_single (r_s, i) (fun p' _ hp' => by simp [Pi.single_eq_of_ne hp'])
        (fun h => (h (Finset.mem_univ _)).elim)]
      simp
    have hrange_Φ_ge : Module.finrank K (LinearMap.range (πBlock r_s)) ≤
        Module.finrank K (LinearMap.range Φ) := by
      have h1 : LinearMap.range (Φ.comp yT) ≤ LinearMap.range Φ := LinearMap.range_comp_le_range yT Φ
      have h2 : LinearMap.range ((2 * β r_s) • πBlock r_s) = LinearMap.range (πBlock r_s) := by
        have hne : (2 * β r_s) ≠ 0 := mul_ne_zero two_ne_zero hβne
        ext v
        simp only [LinearMap.mem_range, LinearMap.smul_apply]
        constructor
        · rintro ⟨ξ, rfl⟩; exact ⟨(2 * β r_s) • ξ, by simp⟩
        · rintro ⟨ξ, rfl⟩
          refine ⟨(2 * β r_s)⁻¹ • ξ, ?_⟩
          rw [map_smul, smul_smul, mul_inv_cancel₀ hne, one_smul]
      rw [← h2, ← hΦyT]
      exact Submodule.finrank_mono h1
    -- Lower bound on `finrank (ker Φ)`: `u_* = 1 - (α r_s / β r_s) • y` is a unit in `A`, and `u_* • range T ≤ ker Φ`!
    let lam : K := α r_s / β r_s
    let u_s : A := 1 - lam • y
    have hu_unit : IsUnit u_s := by
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro hmem
      have h1mem : (1 : A) ∈ IsLocalRing.maximalIdeal A := by
        have h2 : lam • y ∈ IsLocalRing.maximalIdeal A := by
          rw [Algebra.smul_def]
          exact (IsLocalRing.maximalIdeal A).mul_mem_left _ hy_mA
        have h3 := (IsLocalRing.maximalIdeal A).add_mem hmem h2
        simp only [u_s, sub_add_cancel] at h3
        exact h3
      exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).mpr h1mem)
    let uT : privateAnn D q →ₗ[K] mA :=
      { toFun := fun ξ => ⟨u_s * (T ξ).1, (IsLocalRing.maximalIdeal A).mul_mem_left u_s (T ξ).2⟩
        map_add' := fun _ _ => by apply Subtype.ext; simp [mul_add]
        map_smul' := fun c ξ => by
          apply Subtype.ext
          change u_s * (T (c • ξ)).1 = c • (u_s * (T ξ).1)
          rw [map_smul]
          change u_s * (c • (T ξ).1) = c • (u_s * (T ξ).1)
          rw [mul_smul_comm] }
    have huT_inj : Function.Injective uT := by
      rw [injective_iff_map_eq_zero]
      intro ξ hξ
      have hval : u_s * (T ξ).1 = 0 := congrArg Subtype.val hξ
      have hT0 : T ξ = 0 := Subtype.ext (hu_unit.mul_right_eq_zero.mp hval)
      exact hT_inj (hT0.trans (map_zero T).symm)
    have huT_le_ker : LinearMap.range uT ≤ LinearMap.ker Φ := by
      rintro _ ⟨ξ, rfl⟩
      rw [LinearMap.mem_ker]
      ext i
      change Λ (u_s * Ideal.Quotient.mk J (linU ξ.1) * Ideal.Quotient.mk J (MvPolynomial.X (Sum.inr (r_s, i)))) = 0
      dsimp only [u_s]
      rw [sub_mul, sub_mul, one_mul, smul_mul_assoc, smul_mul_assoc, map_sub, map_smul, smul_eq_mul,
        ← linU_single (r_s, i), hpair0 ξ.1 ξ.2 (Pi.single (r_s, i) 1),
        hpair1 ξ.1 ξ.2 (Pi.single (r_s, i) 1)]
      rw [Finset.sum_eq_single (r_s, i) (fun p' _ hp' => by simp [Pi.single_eq_of_ne hp'])
        (fun h => (h (Finset.mem_univ _)).elim)]
      rw [Finset.sum_eq_single (r_s, i) (fun p' _ hp' => by simp [Pi.single_eq_of_ne hp'])
        (fun h => (h (Finset.mem_univ _)).elim)]
      simp only [Pi.single_eq_same, mul_one, lam]
      field_simp [hβne]
      ring
    have hker_Φ_ge : Module.finrank K (privateAnn D q) ≤ Module.finrank K (LinearMap.ker Φ) := by
      have h1 : Module.finrank K (privateAnn D q) = Module.finrank K (LinearMap.range uT) :=
        (LinearEquiv.ofInjective uT huT_inj).finrank_eq
      rw [h1]
      exact Submodule.finrank_mono huT_le_ker
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    omega
  -- Helper: `β s = 0 ↔ ∃ c ≠ 0, D.pt q = c • pointVec (L s)`!
  have hβ_zero_iff : ∀ s : Fin k, β s = 0 → ∃ c : K, c ≠ 0 ∧ D.pt q = c • pointVec (L s) := by
    intro s hβ0
    have hcross : pq 1 * L s 0 = pq 0 * L s 1 := by
      have hsub : pq 1 * L s 0 - pq 0 * L s 1 = 0 := by
        have h1 : pq 1 * L s 0 + -pq 0 * L s 1 = 0 := by
          simpa [β, yMP, Matrix.cons_val_zero, Matrix.cons_val_one] using hβ0
        rw [← h1]; ring
      exact sub_eq_zero.mp hsub
    by_cases hLs0 : L s 0 ≠ 0
    · refine ⟨pq 0 / L s 0, ?_, ?_⟩
      · intro hc0
        have hpq0 : pq 0 = 0 := (div_eq_zero_iff.mp hc0).resolve_right hLs0
        rw [hpq0, zero_mul] at hcross
        have hpq1 : pq 1 = 0 := (mul_eq_zero.mp hcross).resolve_right hLs0
        exact hpq_ne (by funext i; fin_cases i <;> assumption)
      · funext idx
        cases idx with
        | inl a =>
          fin_cases a
          · simp [pointVec, pq, div_mul_cancel₀ _ hLs0]
          · simp only [pointVec, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, Fin.mk_one]
            change pq 1 = pq 0 / L s 0 * L s 1
            rw [div_mul_eq_mul_div, ← hcross, mul_div_cancel_right₀ _ hLs0]
        | inr p => simp [pointVec, hon p]
    · push Not at hLs0
      have hLs1 : L s 1 ≠ 0 := fun h1 => hL.1 s (by funext i; fin_cases i <;> assumption)
      rw [hLs0, mul_zero] at hcross
      have hpq0 : pq 0 = 0 := (mul_eq_zero.mp hcross.symm).resolve_right hLs1
      refine ⟨pq 1 / L s 1, ?_, ?_⟩
      · intro hc0
        have hpq1 : pq 1 = 0 := (div_eq_zero_iff.mp hc0).resolve_right hLs1
        exact hpq_ne (by funext i; fin_cases i <;> assumption)
      · funext idx
        cases idx with
        | inl a =>
          fin_cases a
          · simp [pointVec, pq, hLs0, hpq0]
          · simp [pointVec, pq, div_mul_cancel₀ _ hLs1]
        | inr p => simp [pointVec, hon p]
  -- Helper: `finrank (privateAnn D q) ≤ ∑ r : Fin k, finrank (range (πBlock r))`.
  have hsum_blocks : Module.finrank K (privateAnn D q) ≤
      ∑ r : Fin k, Module.finrank K (LinearMap.range (πBlock r)) := by
    let πAll : privateAnn D q →ₗ[K] (∀ r : Fin k, LinearMap.range (πBlock r)) :=
      LinearMap.pi fun r => (πBlock r).rangeRestrict
    have hinj : Function.Injective πAll := by
      rw [injective_iff_map_eq_zero]
      intro ξ hξ
      apply Subtype.ext
      funext ⟨r, i⟩
      have hr := congrFun hξ r
      exact congrFun (congrArg Subtype.val hr) i
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Module.finrank_pi_fintype] at hle
  constructor
  · -- Part (1): extra on-line point `q ∈ A \ S`
    intro hextra
    have hβ_all : ∀ r : Fin k, β r ≠ 0 := fun r h0 => by
      obtain ⟨c, _, hc⟩ := hβ_zero_iff r h0
      exact hextra r c hc
    -- Pigeonhole over `Fin k` (`k ≥ 2 > 0`): `∃ r_s, finrank (privateAnn D q) ≤ k * finrank (range (πBlock r_s))`
    have hpig : ∃ r_s : Fin k, Module.finrank K (privateAnn D q) ≤
        k * Module.finrank K (LinearMap.range (πBlock r_s)) := by
      by_contra hno
      push Not at hno
      have hlt : ∑ r : Fin k, k * Module.finrank K (LinearMap.range (πBlock r)) <
          ∑ _r : Fin k, Module.finrank K (privateAnn D q) :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun r _ => hno r
      rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
      have : k * Module.finrank K (privateAnn D q) ≤
          k * ∑ r : Fin k, Module.finrank K (LinearMap.range (πBlock r)) :=
        Nat.mul_le_mul_left k hsum_blocks
      omega
    obtain ⟨r_s, hr_s⟩ := hpig
    have hlen_ge := hunit_bound r_s (hβ_all r_s)
    -- `k * schemeLen ≥ k + k * d_* + k * t ≥ k + (k + 1) * t`
    have hmul := Nat.mul_le_mul_left k hlen_ge
    unfold compSurplus at hsurp_pos ⊢
    -- Expand `k * (1 + d_* + t) ≤ k * schemeLen`:
    have h1 : k + Module.finrank K (privateAnn D q) + k * Module.finrank K (privateAnn D q) ≤
        k * schemeLen (D.comp q) := by
      have : k * (1 + Module.finrank K (LinearMap.range (πBlock r_s)) + Module.finrank K (privateAnn D q)) =
          k + k * Module.finrank K (LinearMap.range (πBlock r_s)) + k * Module.finrank K (privateAnn D q) := by
        ring
      omega
    have h2 : (k + 1) * (compUDim (D.Fcomp q) - decompOmega D) ≤
        (k + 1) * Module.finrank K (privateAnn D q) := Nat.mul_le_mul_left (k + 1) hpriv_dim
    have h3 : (k + 1) * Module.finrank K (privateAnn D q) =
        Module.finrank K (privateAnn D q) + k * Module.finrank K (privateAnn D q) := by ring
    have h4 : k * schemeLen (D.comp q) =
        k * compUDim (D.Fcomp q) + k * (schemeLen (D.comp q) - compUDim (D.Fcomp q)) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hle_len]
    by_cases hdom : decompOmega D ≤ compUDim (D.Fcomp q)
    · have h5 : (k + 1) * (compUDim (D.Fcomp q) - decompOmega D) + (k + 1) * decompOmega D =
          (k + 1) * compUDim (D.Fcomp q) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hdom]
      have h6 : (k + 1) * compUDim (D.Fcomp q) = compUDim (D.Fcomp q) + k * compUDim (D.Fcomp q) := by ring
      omega
    · have h5 : compUDim (D.Fcomp q) ≤ decompOmega D := by omega
      have h6 : k ≤ k * (schemeLen (D.comp q) - compUDim (D.Fcomp q)) :=
        Nat.le_mul_of_pos_right k (by omega)
      have h7 : decompOmega D ≤ (k + 1) * decompOmega D :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
  · -- Part (2): target point `q = p_s ∈ A ∩ S`
    rintro ⟨s, c, hcne, hpts⟩
    have hβ_other : ∀ r : Fin k, r ≠ s → β r ≠ 0 := fun r hrs h0 => by
      obtain ⟨c', hc'ne, hc'⟩ := hβ_zero_iff r h0
      have hsc : c • pointVec (k := k) (m := m) (L s) = c' • pointVec (L r) := hpts.symm.trans hc'
      apply hL.2 r s hrs (c'⁻¹ * c)
      funext a
      have ha := congrFun hsc (Sum.inl a)
      simp only [pointVec, Sum.elim_inl, Pi.smul_apply, smul_eq_mul] at ha ⊢
      rw [mul_assoc, ha, inv_mul_cancel_left₀ hc'ne]
    -- `finrank (range (πBlock s)) ≤ m`, so `finrank (privateAnn D q) - m ≤ ∑ r ∈ univ.erase s, finrank (range (πBlock r))`.
    have hs_le_m : Module.finrank K (LinearMap.range (πBlock s)) ≤ m := by
      have := Submodule.finrank_le (LinearMap.range (πBlock s))
      simpa [Module.finrank_pi, Fintype.card_fin] using this
    have hsum_erase : Module.finrank K (privateAnn D q) - m ≤
        ∑ r ∈ Finset.univ.erase s, Module.finrank K (LinearMap.range (πBlock r)) := by
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun r => Module.finrank K (LinearMap.range (πBlock r))) (Finset.mem_univ s)
      omega
    have herase_card : (Finset.univ.erase s).card = k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin]
    have herase_ne : (Finset.univ.erase s).Nonempty :=
      Finset.card_pos.mp (by omega)
    have hpig : ∃ r_s ∈ Finset.univ.erase s,
        Module.finrank K (privateAnn D q) - m ≤
          (k - 1) * Module.finrank K (LinearMap.range (πBlock r_s)) := by
      by_contra hno
      push Not at hno
      have hlt : ∑ r ∈ Finset.univ.erase s, (k - 1) * Module.finrank K (LinearMap.range (πBlock r)) <
          ∑ _r ∈ Finset.univ.erase s, (Module.finrank K (privateAnn D q) - m) :=
        Finset.sum_lt_sum_of_nonempty herase_ne hno
      rw [← Finset.mul_sum, Finset.sum_const, herase_card, smul_eq_mul] at hlt
      have := Nat.mul_le_mul_left (k - 1) hsum_erase
      omega
    obtain ⟨r_s, hr_s_mem, hr_s⟩ := hpig
    have hr_s_ne : r_s ≠ s := Finset.ne_of_mem_erase hr_s_mem
    have hlen_ge := hunit_bound r_s (hβ_other r_s hr_s_ne)
    have hmul := Nat.mul_le_mul_left (k - 1) hlen_ge
    unfold compSurplus at hsurp_pos ⊢
    have h1 : (k - 1) + (Module.finrank K (privateAnn D q) - m) +
        (k - 1) * Module.finrank K (privateAnn D q) ≤
        (k - 1) * schemeLen (D.comp q) := by
      have : (k - 1) * (1 + Module.finrank K (LinearMap.range (πBlock r_s)) + Module.finrank K (privateAnn D q)) =
          (k - 1) + (k - 1) * Module.finrank K (LinearMap.range (πBlock r_s)) +
            (k - 1) * Module.finrank K (privateAnn D q) := by ring
      omega
    have hmul_split : ∀ a : ℕ, k * a = a + (k - 1) * a := fun a => by
      have : k = 1 + (k - 1) := by omega
      calc k * a = (1 + (k - 1)) * a := congrArg (· * a) this
        _ = a + (k - 1) * a := by rw [Nat.add_mul, one_mul]
    have h2 : k * Module.finrank K (privateAnn D q) ≤
        m + (Module.finrank K (privateAnn D q) - m) + (k - 1) * Module.finrank K (privateAnn D q) := by
      have := hmul_split (Module.finrank K (privateAnn D q))
      omega
    have h3 : (k - 1) * schemeLen (D.comp q) =
        (k - 1) * compUDim (D.Fcomp q) + (k - 1) * (schemeLen (D.comp q) - compUDim (D.Fcomp q)) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hle_len]
    have h4 : k * (compUDim (D.Fcomp q) - decompOmega D) ≤ k * Module.finrank K (privateAnn D q) :=
      Nat.mul_le_mul_left k hpriv_dim
    by_cases hdom : decompOmega D ≤ compUDim (D.Fcomp q)
    · have h5 : k * (compUDim (D.Fcomp q) - decompOmega D) + k * decompOmega D =
          k * compUDim (D.Fcomp q) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hdom]
      have h6 := hmul_split (compUDim (D.Fcomp q))
      omega
    · have h5 : compUDim (D.Fcomp q) ≤ decompOmega D := by omega
      have h6 : k - 1 ≤ (k - 1) * (schemeLen (D.comp q) - compUDim (D.Fcomp q)) :=
        Nat.le_mul_of_pos_right (k - 1) (by omega)
      have h7 : decompOmega D ≤ k * decompOmega D :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega

end CubicHelpers

end Apolar071

end
