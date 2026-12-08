/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Apolar071.Defs.Counterexample
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Core Algebraic Lemmas (Lane B: Symmetric Submatrix Rank and Local-Ring Unit-Invariance)

Proofs of Lemma 3.2(1) (symmetric submatrix rank bound) and Lemma 3.2(2) (local-ring
unit-invariance of `ker(B_λ|_m)` for nilpotent `y ∈ m`).
-/

public section

namespace Apolar071

universe u

private lemma dotProduct_linearEquiv_finrank {K : Type u} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (hMsym : M.IsSymm) :
    M.rank = Module.finrank K (LinearMap.range M.toBilin') := by
  let e : (Fin n → K) →ₗ[K] ((Fin n → K) →ₗ[K] K) :=
    { toFun := fun v =>
        { toFun := fun w => dotProduct v w
          map_add' := fun w₁ w₂ => dotProduct_add v w₁ w₂
          map_smul' := fun c w => by simp [dotProduct_smul] }
      map_add' := fun v₁ v₂ => LinearMap.ext fun w => add_dotProduct v₁ v₂ w
      map_smul' := fun c v => LinearMap.ext fun w => by simp [smul_dotProduct] }
  have he_inj : Function.Injective e := by
    intro v₁ v₂ h
    funext i
    have hi := LinearMap.congr_fun h (Pi.single i 1)
    simpa [e] using hi
  have hcomp : M.toBilin' = e.comp M.mulVecLin := by
    refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
    change Matrix.toBilin' M v w = dotProduct (M.mulVec v) w
    rw [Matrix.toBilin'_apply', Matrix.dotProduct_mulVec]
    have hT : M.vecMul v = M.mulVec v := by
      rw [← Matrix.mulVec_transpose, hMsym.eq]
    rw [hT]
  rw [Matrix.rank, hcomp, LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective e he_inj (LinearMap.range M.mulVecLin)).finrank_eq

/-- Lemma 3.2(1): Symmetric submatrix rank bound `rank(M) ≤ rank(M|_{S × S}) + 2c`. -/
theorem proof_lem_3_2_submatrix_rank
    {K : Type u} [Field K] {n c : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (hMsym : M.IsSymm)
    (S : Submodule K (Fin n → K)) (hcodim : Module.finrank K S + c = n) :
    M.rank ≤ Module.finrank K (LinearMap.range (M.toBilin'.restrict S)) + 2 * c := by
  rw [dotProduct_linearEquiv_finrank M hMsym]
  obtain ⟨S', hcompl⟩ := Submodule.exists_isCompl S
  have hS'_dim : Module.finrank K S' = c := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [Module.finrank_fin_fun] at hsum
    omega
  let TS : S →ₗ[K] ((Fin n → K) →ₗ[K] K) := LinearMap.comp M.toBilin' S.subtype
  let TS' : S' →ₗ[K] ((Fin n → K) →ₗ[K] K) := LinearMap.comp M.toBilin' S'.subtype
  have hrange_le : LinearMap.range M.toBilin' ≤ LinearMap.range TS ⊔ LinearMap.range TS' := by
    rintro _ ⟨v, rfl⟩
    have hv : v ∈ S ⊔ S' := by rw [hcompl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hv with ⟨s, hs, s', hs', rfl⟩
    rw [map_add]
    exact Submodule.add_mem_sup ⟨⟨s, hs⟩, rfl⟩ ⟨⟨s', hs'⟩, rfl⟩
  have hstep1 : Module.finrank K (LinearMap.range M.toBilin') ≤
      Module.finrank K (LinearMap.range TS) + c := by
    have hsup : Module.finrank K ↥(LinearMap.range TS ⊔ LinearMap.range TS') ≤
        Module.finrank K (LinearMap.range TS) + Module.finrank K (LinearMap.range TS') := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range TS) (LinearMap.range TS')
      omega
    calc Module.finrank K (LinearMap.range M.toBilin')
        ≤ Module.finrank K ↥(LinearMap.range TS ⊔ LinearMap.range TS') :=
          Submodule.finrank_mono hrange_le
      _ ≤ Module.finrank K (LinearMap.range TS) + Module.finrank K (LinearMap.range TS') := hsup
      _ ≤ Module.finrank K (LinearMap.range TS) + Module.finrank K S' := by
          gcongr
          exact LinearMap.finrank_range_le TS'
      _ = Module.finrank K (LinearMap.range TS) + c := by rw [hS'_dim]
  let ρ : ((Fin n → K) →ₗ[K] K) →ₗ[K] (S →ₗ[K] K) := LinearMap.lcomp K K S.subtype
  have hρ_comp : ρ.comp TS = M.toBilin'.restrict S :=
    LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
  have hρ_surj : Function.Surjective ρ := by
    intro g
    let projS : (Fin n → K) →ₗ[K] S := S.projectionOnto S' hcompl
    refine ⟨g.comp projS, LinearMap.ext fun v => ?_⟩
    change g (projS v.1) = g v
    congr 1
    exact Submodule.projectionOnto_apply_left hcompl v
  have hker_ρ : Module.finrank K (LinearMap.ker ρ) = c := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ρ
    rw [LinearMap.range_eq_top.mpr hρ_surj, finrank_top] at hrn
    have hdual_S : Module.finrank K (S →ₗ[K] K) = Module.finrank K S :=
      Subspace.dual_finrank_eq
    have hdual_V : Module.finrank K ((Fin n → K) →ₗ[K] K) = n := by
      rw [Subspace.dual_finrank_eq, Module.finrank_fin_fun]
    rw [hdual_S, hdual_V] at hrn
    omega
  have hstep2 : Module.finrank K (LinearMap.range TS) ≤
      Module.finrank K (LinearMap.range (M.toBilin'.restrict S)) + c := by
    have hrn1 := LinearMap.finrank_range_add_finrank_ker TS
    have hrn2 := LinearMap.finrank_range_add_finrank_ker (ρ.comp TS)
    set Q := LinearMap.ker (ρ.comp TS)
    set P := LinearMap.ker TS
    have hrange2 : LinearMap.range (ρ.comp TS) = LinearMap.range (M.toBilin'.restrict S) := by
      rw [hρ_comp]
    rw [hrange2] at hrn2
    have hPQ : P ≤ Q := fun x hx => by
      simp only [Q, LinearMap.mem_ker, LinearMap.comp_apply]
      rw [LinearMap.mem_ker.mp hx, map_zero]
    obtain ⟨R, hPR⟩ := Submodule.exists_isCompl P
    have hQ_eq : Q = P ⊔ (Q ⊓ R) := by
      apply le_antisymm
      · intro x hx
        have htop : x ∈ P ⊔ R := by rw [hPR.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp htop with ⟨p, hp, r, hr, rfl⟩
        have hrQ : r ∈ Q := by
          have := Q.sub_mem hx (hPQ hp)
          simpa using this
        exact Submodule.add_mem_sup hp ⟨hrQ, hr⟩
      · exact sup_le hPQ inf_le_left
    have hinf_bot : P ⊓ (Q ⊓ R) = ⊥ := by
      rw [← inf_assoc, inf_comm P Q, inf_assoc, hPR.inf_eq_bot, inf_bot_eq]
    have hfin_Q : Module.finrank K Q = Module.finrank K P + Module.finrank K ↥(Q ⊓ R) := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq P (Q ⊓ R)
      rw [← hQ_eq, hinf_bot, finrank_bot, add_zero] at h
      exact h
    let fQR : ↥(Q ⊓ R) →ₗ[K] LinearMap.ker ρ :=
      { toFun := fun x => ⟨TS x.1, x.2.1⟩
        map_add' := fun x y => Subtype.ext (TS.map_add x.1 y.1)
        map_smul' := fun r x => Subtype.ext (TS.map_smul r x.1) }
    have hfQR_inj : Function.Injective fQR := by
      intro x y hxy
      have hsub : x.1 - y.1 ∈ P := by
        show TS (x.1 - y.1) = 0
        rw [map_sub, sub_eq_zero]
        exact congrArg Subtype.val hxy
      have hmem : x.1 - y.1 ∈ P ⊓ (Q ⊓ R) := ⟨hsub, (Q ⊓ R).sub_mem x.2 y.2⟩
      rw [hinf_bot, Submodule.mem_bot, sub_eq_zero] at hmem
      exact Subtype.ext hmem
    have hQR_le : Module.finrank K ↥(Q ⊓ R) ≤ Module.finrank K (LinearMap.ker ρ) :=
      LinearMap.finrank_le_finrank_of_injective hfQR_inj
    omega
  omega

/-- Lemma 3.2(2): Local-ring unit-invariance for `B_λ(a, b) = Λ((1 + λ y) a b)` on `m × m`. -/
theorem proof_lem_3_2_unit_invariance
    {K : Type u} [Field K] {A : Type u} [CommRing A] [Algebra K A]
    [FiniteDimensional K A] [IsLocalRing A]
    (y : A) (hy : y ∈ IsLocalRing.maximalIdeal A)
    (Λ : A →ₗ[K] K) (lam : K) :
    ∀ a ∈ IsLocalRing.maximalIdeal A,
      (∀ b ∈ IsLocalRing.maximalIdeal A, Λ ((1 + lam • y) * a * b) = 0) ↔
      (∀ b ∈ IsLocalRing.maximalIdeal A, Λ (a * b) = 0) := by
  have hu_notMem : (1 + lam • y) ∉ IsLocalRing.maximalIdeal A := by
    intro hmem
    have hly : lam • y ∈ IsLocalRing.maximalIdeal A := by
      rw [Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ hy
    have h1 : (1 : A) ∈ IsLocalRing.maximalIdeal A := by
      have hsub := Ideal.sub_mem _ hmem hly
      simp at hsub
    exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  obtain ⟨u, hu⟩ := IsLocalRing.notMem_maximalIdeal.mp hu_notMem
  intro a _ha
  constructor
  · intro h b hb
    have hb' : (u⁻¹ : Aˣ) * b ∈ IsLocalRing.maximalIdeal A :=
      Ideal.mul_mem_left _ _ hb
    have h0 := h ((u⁻¹ : Aˣ) * b) hb'
    have heq : (1 + lam • y) * a * ((u⁻¹ : Aˣ) * b) = a * b := by
      rw [← hu]
      calc (u : A) * a * ((u⁻¹ : Aˣ) * b)
          = a * ((u : A) * (u⁻¹ : Aˣ) * b) := by ring
        _ = a * b := by simp
    rwa [heq] at h0
  · intro h b hb
    have hb' : (1 + lam • y) * b ∈ IsLocalRing.maximalIdeal A :=
      Ideal.mul_mem_left _ _ hb
    have h0 := h ((1 + lam • y) * b) hb'
    have heq : a * ((1 + lam • y) * b) = (1 + lam • y) * a * b := by ring
    rwa [heq] at h0

end Apolar071

end
