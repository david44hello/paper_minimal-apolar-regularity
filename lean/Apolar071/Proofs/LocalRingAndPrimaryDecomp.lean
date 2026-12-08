/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Apolar071.Defs.Counterexample
public import Apolar071.Proofs.ArtinianDualityAndReduction
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# Local Ring Structure and Primary Decomposition for Zero-Dimensional Schemes

Proves:
1. Every linear form `y₀ ∈ R₁` with `y₀(v) = 1` is a non-zerodivisor on `R / I` for a local
   `0`-dimensional scheme `IsLocalSchemeAt I v`, and the dehomogenization `A = R / (I ⊔ (y₀ - 1))`
   is a finite-dimensional local Artinian `K`-algebra of length `schemeLen I` with maximal ideal
   `mA = ker(eval v)` and nonzero socle whenever `schemeLen I ≥ 2`.
2. Exact primary decomposition `I = ⨅ q, I_q` of any `0`-dimensional scheme `I` over an
   algebraically closed field of characteristic `0`, with `∑ q, len(I_q) = len(I)`, exact support
   classification, finite-dimensional apolarity splitting `F = ∑ q, F_q`, and extraction of a
   `CubicDecomp K m L`.
-/

public section

namespace Apolar071

universe u v

section LocalRingAndPrimaryDecomp

variable {K : Type u} [Field K] {ι : Type v}

/-! ### 1. Finite-dimensional `K`-algebras over an algebraically closed field -/

lemma isArtinianRing_of_finiteDimensional {A : Type*} [CommRing A] [Algebra K A]
    [FiniteDimensional K A] : IsArtinianRing A :=
  isArtinian_of_tower K (inferInstance : IsArtinian K A)

lemma algHom_of_isMaximal_of_isAlgClosed [IsAlgClosed K] {A : Type*} [CommRing A] [Algebra K A]
    [FiniteDimensional K A] (M : Ideal A) [M.IsMaximal] :
    ∃ φ : A →ₐ[K] K, RingHom.ker φ.toRingHom = M := by
  let _ : Field (A ⧸ M) := Ideal.Quotient.field M
  have _ : FiniteDimensional K (A ⧸ M) := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ K M).toLinearMap Ideal.Quotient.mk_surjective
  have _ : Algebra.IsIntegral K (A ⧸ M) := Algebra.IsIntegral.of_finite K (A ⧸ M)
  have hbij : Function.Bijective (Algebra.ofId K (A ⧸ M)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := A ⧸ M)
  let e : K ≃ₐ[K] (A ⧸ M) := AlgEquiv.ofBijective (Algebra.ofId K (A ⧸ M)) hbij
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K M), ?_⟩
  ext a
  simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply,
    Ideal.Quotient.mkₐ_eq_mk]
  change e.symm (Ideal.Quotient.mk M a) = 0 ↔ a ∈ M
  rw [map_eq_zero_iff e.symm e.symm.injective, Ideal.Quotient.eq_zero_iff_mem]

lemma algHom_eq_eval_mvPolynomial
    (J : Ideal (MvPolynomial ι K)) (φ : (MvPolynomial ι K ⧸ J) →ₐ[K] K) :
    let v : ι → K := fun a => φ (Ideal.Quotient.mk J (MvPolynomial.X a))
    ∀ f : MvPolynomial ι K, φ (Ideal.Quotient.mk J f) = MvPolynomial.eval v f := by
  intro v f
  have hcomp : φ.comp (Ideal.Quotient.mkₐ K J) = MvPolynomial.aeval v := by
    apply MvPolynomial.algHom_ext
    intro a
    simp [v]
  simpa [MvPolynomial.aeval_def, MvPolynomial.eval_eq'] using AlgHom.congr_fun hcomp f

lemma eval_homogeneous_smul [Fintype ι] [DecidableEq ι] {d : ℕ} (c : K) (v : ι → K)
    (f : MvPolynomial ι K) (hf : f.IsHomogeneous d) :
    MvPolynomial.eval (c • v) f = c ^ d * MvPolynomial.eval v f := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hw : ∑ a : ι, α a = d := by
    rw [← finsupp_weight_one_eq_sum]
    exact hf (MvPolynomial.mem_support_iff.mp hα)
  have hprod : ∏ a : ι, (c • v) a ^ α a = c ^ d * ∏ a : ι, v a ^ α a := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
    rw [Finset.prod_pow_eq_pow_sum, hw]
  rw [hprod]
  ring

lemma eval_homogeneous_one_zero [Fintype ι] [DecidableEq ι] (f : MvPolynomial ι K)
    (hf : f.IsHomogeneous 1) :
    MvPolynomial.eval (0 : ι → K) f = 0 := by
  have h := eval_homogeneous_smul (0 : K) (0 : ι → K) f hf
  simpa using h

lemma eval_nzd_ne_zero_of_inSupport [Fintype ι] [DecidableEq ι]
    {I : Ideal (MvPolynomial ι K)} (hI : IsZeroDimScheme I)
    {y₀ : MvPolynomial ι K} (hy₀ : y₀.IsHomogeneous 1)
    (hnzd : ∀ h : MvPolynomial ι K, y₀ * h ∈ I → h ∈ I)
    {v : ι → K} (hv : InSupport I v) :
    MvPolynomial.eval v y₀ ≠ 0 := by
  intro hzero
  let J := I ⊔ Ideal.span ({y₀ - 1} : Set (MvPolynomial ι K))
  let A := MvPolynomial ι K ⧸ J
  have hfin_eq : Module.finrank K A = schemeLen I := dehomog_finrank_eq_schemeLen hI hy₀ hnzd
  have hpos : 0 < schemeLen I := (schemeLen_pos hI).1
  have _ : FiniteDimensional K A := Module.finite_of_finrank_pos (hfin_eq.symm ▸ hpos)
  apply hv.1
  funext a
  have hint : IsIntegral K (Ideal.Quotient.mk J (MvPolynomial.X a)) :=
    Algebra.IsIntegral.isIntegral _
  obtain ⟨p, hpmonic, hp0⟩ := hint
  let N := p.natDegree
  let H : MvPolynomial ι K :=
    ∑ i ∈ Finset.range (N + 1),
      MvPolynomial.C (p.coeff i) * y₀ ^ (N - i) * MvPolynomial.X a ^ i
  have hH_homog : H.IsHomogeneous N := by
    apply MvPolynomial.IsHomogeneous.sum
    intro i hi
    have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 : (MvPolynomial.C (p.coeff i) * y₀ ^ (N - i)).IsHomogeneous (N - i) := by
      simpa using (MvPolynomial.isHomogeneous_C ι (p.coeff i)).mul (hy₀.pow (N - i))
    have h2 : (MvPolynomial.X a ^ i : MvPolynomial ι K).IsHomogeneous i := by
      simpa using (MvPolynomial.isHomogeneous_X K a).pow i
    have h3 := h1.mul h2
    rwa [Nat.sub_add_cancel hiN] at h3
  have hy₀_one : Ideal.Quotient.mk J y₀ = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk J), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
  have hH_memJ : H ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hsum : Ideal.Quotient.mk J H =
        Polynomial.aeval (Ideal.Quotient.mk J (MvPolynomial.X a)) p := by
      rw [Polynomial.aeval_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_mul, map_pow, map_pow, hy₀_one, one_pow, mul_one, Algebra.smul_def]
      rfl
    rw [hsum, Polynomial.aeval_def]
    exact hp0
  have hH_memI : H ∈ I := mem_ideal_of_mem_sup_span_sub_one hI.1 hy₀ hnzd hH_homog hH_memJ
  have hev0 : MvPolynomial.eval v H = 0 := hv.2 H hH_memI
  have hevH : MvPolynomial.eval v H = v a ^ N := by
    simp only [H, map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, hzero]
    rw [Finset.sum_range_succ]
    have hprev : ∑ x ∈ Finset.range N, p.coeff x * (0 : K) ^ (N - x) * v a ^ x = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hpos_sub : 0 < N - i := Nat.sub_pos_of_lt (Finset.mem_range.mp hi)
      rw [zero_pow (Nat.ne_of_gt hpos_sub), mul_zero, zero_mul]
    rw [hprev, zero_add, Nat.sub_self, pow_zero, mul_one]
    have hlc : p.coeff N = 1 := hpmonic
    rw [hlc, one_mul]
  rw [hevH] at hev0
  exact eq_zero_of_pow_eq_zero hev0

/-! ### 2. Local ring structure of `IsLocalSchemeAt I v` -/

lemma localScheme_nzd [Fintype ι] [DecidableEq ι] [CharZero K] [IsAlgClosed K]
    {I : Ideal (MvPolynomial ι K)} {v : ι → K} (hloc : IsLocalSchemeAt I v)
    {y₀ : MvPolynomial ι K} (hy₀ : y₀.IsHomogeneous 1) (hev : MvPolynomial.eval v y₀ = 1) :
    ∀ h : MvPolynomial ι K, y₀ * h ∈ I → h ∈ I := by
  obtain ⟨⟨z₀, hz₀_mem⟩, _, hz₀_nzd⟩ :=
    exists_linear_nzd hloc.1.2.1 (isZeroDimScheme_ne_top hloc.1) ∅ (by simp)
  have hz₀ : z₀.IsHomogeneous 1 := (MvPolynomial.mem_homogeneousSubmodule 1 z₀).mp hz₀_mem
  let Jz := I ⊔ Ideal.span ({z₀ - 1} : Set (MvPolynomial ι K))
  let B := MvPolynomial ι K ⧸ Jz
  have hfin_eq : Module.finrank K B = schemeLen I := dehomog_finrank_eq_schemeLen hloc.1 hz₀ hz₀_nzd
  have _ : FiniteDimensional K B := Module.finite_of_finrank_pos (hfin_eq.symm ▸ (schemeLen_pos hloc.1).1)
  have _ : IsArtinianRing B := isArtinianRing_of_finiteDimensional (K := K)
  have hy₀_unit : IsUnit (Ideal.Quotient.mk Jz y₀) := by
    by_contra hnu
    obtain ⟨M, hMmax, hMmem⟩ := Ideal.exists_le_maximal (Ideal.span {Ideal.Quotient.mk Jz y₀})
      (Ideal.span_singleton_ne_top hnu)
    have hmemM : Ideal.Quotient.mk Jz y₀ ∈ M := hMmem (Ideal.subset_span (Set.mem_singleton _))
    obtain ⟨φ, hφker⟩ := algHom_of_isMaximal_of_isAlgClosed (K := K) M
    let w : ι → K := fun a => φ (Ideal.Quotient.mk Jz (MvPolynomial.X a))
    have hφeval : ∀ f, φ (Ideal.Quotient.mk Jz f) = MvPolynomial.eval w f :=
      algHom_eq_eval_mvPolynomial Jz φ
    have hwz : MvPolynomial.eval w z₀ = 1 := by
      have hz1 : Ideal.Quotient.mk Jz z₀ = 1 := by
        rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk Jz), ← map_sub]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
      rw [← hφeval, hz1, map_one]
    have hw_ne : w ≠ 0 := by
      intro h0
      rw [h0, eval_homogeneous_one_zero z₀ hz₀] at hwz
      exact zero_ne_one hwz
    have hw_supp : InSupport I w := by
      refine ⟨hw_ne, fun f hf => ?_⟩
      rw [← hφeval]
      have hf0 : Ideal.Quotient.mk Jz f = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left hf)
      rw [hf0, map_zero]
    obtain ⟨c, hcne, hwc⟩ := (hloc.2 w).mp hw_supp
    have hwy : MvPolynomial.eval (c • v) y₀ = 0 := by
      rw [← hwc, ← hφeval]
      have : Ideal.Quotient.mk Jz y₀ ∈ RingHom.ker φ.toRingHom := hφker.symm ▸ hmemM
      exact this
    rw [eval_homogeneous_smul c v y₀ hy₀, pow_one, hev, mul_one] at hwy
    exact hcne hwy
  intro h hh
  rw [← MvPolynomial.sum_homogeneousComponent h]
  refine Submodule.sum_mem _ fun d _ => ?_
  have hcomp : y₀ * MvPolynomial.homogeneousComponent d h ∈ I := by
    have hmul := homogeneousComponent_mul_linear hy₀ h (d + 1)
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_tsub_cancel_right] at hmul
    rw [← hmul]
    exact hloc.1.1 (y₀ * h) hh (d + 1)
  have hB0 : Ideal.Quotient.mk Jz y₀ * Ideal.Quotient.mk Jz (MvPolynomial.homogeneousComponent d h) = 0 := by
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left hcomp)
  have hcomp_J : MvPolynomial.homogeneousComponent d h ∈ Jz := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact hy₀_unit.mul_right_eq_zero.mp hB0
  exact mem_ideal_of_mem_sup_span_sub_one hloc.1.1 hz₀ hz₀_nzd
    (MvPolynomial.homogeneousComponent_isHomogeneous d h) hcomp_J

lemma localScheme_isLocalRing [Fintype ι] [DecidableEq ι] [CharZero K] [IsAlgClosed K]
    {I : Ideal (MvPolynomial ι K)} {v : ι → K} (hloc : IsLocalSchemeAt I v)
    {y₀ : MvPolynomial ι K} (hy₀ : y₀.IsHomogeneous 1) (hev : MvPolynomial.eval v y₀ = 1) :
    let J := I ⊔ Ideal.span ({y₀ - 1} : Set (MvPolynomial ι K))
    let A := MvPolynomial ι K ⧸ J
    ∃ (_ : IsLocalRing A),
      Module.finrank K A = schemeLen I ∧
      (∀ f : MvPolynomial ι K,
        Ideal.Quotient.mk J f ∈ IsLocalRing.maximalIdeal A ↔ MvPolynomial.eval v f = 0) ∧
      Module.finrank K ((IsLocalRing.maximalIdeal A).restrictScalars K) + 1 = schemeLen I ∧
      IsNilpotent (IsLocalRing.maximalIdeal A) := by
  intro J A
  have hnzd := localScheme_nzd hloc hy₀ hev
  have hfin_eq : Module.finrank K A = schemeLen I := dehomog_finrank_eq_schemeLen hloc.1 hy₀ hnzd
  have hpos : 0 < schemeLen I := (schemeLen_pos hloc.1).1
  have _ : FiniteDimensional K A := Module.finite_of_finrank_pos (hfin_eq.symm ▸ hpos)
  have _ : IsArtinianRing A := isArtinianRing_of_finiteDimensional (K := K)
  have hv_supp : InSupport I v := (hloc.2 v).mpr ⟨1, one_ne_zero, by simp⟩
  have haeval_eq : ∀ f : MvPolynomial ι K, MvPolynomial.aeval v f = MvPolynomial.eval v f := fun f => by
    simp [MvPolynomial.aeval_def, MvPolynomial.eval_eq']
  have hJ_le : J ≤ RingHom.ker (MvPolynomial.aeval v).toRingHom := by
    apply sup_le
    · intro f hf
      change MvPolynomial.aeval v f = 0
      rw [haeval_eq]
      exact hv_supp.2 f hf
    · rw [Ideal.span_singleton_le_iff_mem]
      change MvPolynomial.aeval v (y₀ - 1) = 0
      rw [haeval_eq, map_sub, map_one, hev, sub_self]
  let evA : A →ₐ[K] K := Ideal.Quotient.liftₐ J (MvPolynomial.aeval v) fun f hf => hJ_le hf
  have hevA_mk : ∀ f, evA (Ideal.Quotient.mk J f) = MvPolynomial.eval v f := fun f => by
    change MvPolynomial.aeval v f = MvPolynomial.eval v f
    exact haeval_eq f
  let Mv : Ideal A := RingHom.ker evA.toRingHom
  have hMv_surj : Function.Surjective evA := fun c =>
    ⟨Ideal.Quotient.mk J (MvPolynomial.C c), by rw [hevA_mk, MvPolynomial.eval_C]⟩
  have hMv_max : Mv.IsMaximal := RingHom.ker_isMaximal_of_surjective evA.toRingHom hMv_surj
  have huniq : ∀ M : Ideal A, M.IsMaximal → M = Mv := by
    intro M hM
    obtain ⟨φ, hφker⟩ := algHom_of_isMaximal_of_isAlgClosed (K := K) M
    let w : ι → K := fun a => φ (Ideal.Quotient.mk J (MvPolynomial.X a))
    have hφeval : ∀ f, φ (Ideal.Quotient.mk J f) = MvPolynomial.eval w f :=
      algHom_eq_eval_mvPolynomial J φ
    have hwy : MvPolynomial.eval w y₀ = 1 := by
      have hy1 : Ideal.Quotient.mk J y₀ = 1 := by
        rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk J), ← map_sub]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
      rw [← hφeval, hy1, map_one]
    have hw_ne : w ≠ 0 := by
      intro h0
      rw [h0, eval_homogeneous_one_zero y₀ hy₀] at hwy
      exact zero_ne_one hwy
    have hw_supp : InSupport I w := by
      refine ⟨hw_ne, fun f hf => ?_⟩
      rw [← hφeval]
      have hf0 : Ideal.Quotient.mk J f = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left hf)
      rw [hf0, map_zero]
    obtain ⟨c, hcne, hwc⟩ := (hloc.2 w).mp hw_supp
    have hc1 : c = 1 := by
      rw [hwc, eval_homogeneous_smul c v y₀ hy₀, pow_one, hev, mul_one] at hwy
      exact hwy
    have hwv : w = v := by simp [hwc, hc1]
    rw [← hφker]
    ext a
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    simp only [Mv, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hφeval, hevA_mk, hwv]
  have hlocRing : IsLocalRing A := IsLocalRing.of_unique_max_ideal ⟨Mv, hMv_max, huniq⟩
  let _ := hlocRing
  have hmA_eq : IsLocalRing.maximalIdeal A = Mv :=
    huniq (IsLocalRing.maximalIdeal A) (IsLocalRing.maximalIdeal.isMaximal A)
  have hmA_fin : Module.finrank K ((IsLocalRing.maximalIdeal A).restrictScalars K) + 1 = schemeLen I := by
    have hker_eq : (IsLocalRing.maximalIdeal A).restrictScalars K = LinearMap.ker evA.toLinearMap := by
      ext a
      rw [hmA_eq]
      rfl
    rw [hker_eq]
    have hrange : LinearMap.range evA.toLinearMap = ⊤ :=
      LinearMap.range_eq_top.mpr hMv_surj
    have hrn := LinearMap.finrank_range_add_finrank_ker evA.toLinearMap
    rw [hrange, finrank_top, Module.finrank_self, hfin_eq] at hrn
    omega
  have hnilp : IsNilpotent (IsLocalRing.maximalIdeal A) := by
    have hjac : Ideal.jacobson (⊥ : Ideal A) = IsLocalRing.maximalIdeal A := by
      rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
    rw [← hjac]
    exact IsArtinianRing.isNilpotent_jacobson_bot
  refine ⟨hlocRing, hfin_eq, fun f => ?_, hmA_fin, hnilp⟩
  rw [hmA_eq]
  change evA (Ideal.Quotient.mk J f) = 0 ↔ MvPolynomial.eval v f = 0
  rw [hevA_mk]

lemma exists_nonzero_socle_of_isLocalRing {A : Type*} [CommRing A] [IsLocalRing A]
    (hnilp : IsNilpotent (IsLocalRing.maximalIdeal A))
    (hm_ne : IsLocalRing.maximalIdeal A ≠ ⊥) :
    ∃ s ∈ IsLocalRing.maximalIdeal A, s ≠ 0 ∧
      ∀ b ∈ IsLocalRing.maximalIdeal A, s * b = 0 := by
  classical
  let m := IsLocalRing.maximalIdeal A
  obtain ⟨N, hN⟩ := hnilp
  have hEx : ∃ r : ℕ, 1 ≤ r ∧ m ^ r ≠ ⊥ ∧ m ^ (r + 1) = ⊥ := by
    have h1 : ∃ n : ℕ, m ^ n = ⊥ := ⟨N, hN⟩
    let k := Nat.find h1
    have hk0 : m ^ k = ⊥ := Nat.find_spec h1
    have hk_ne_0 : k ≠ 0 := by
      intro h0
      rw [h0, pow_zero, Ideal.one_eq_top] at hk0
      have h1mem : (1 : A) ∈ (⊥ : Ideal A) := hk0 ▸ Submodule.mem_top
      exact one_ne_zero (Ideal.mem_bot.mp h1mem)
    have hk_ne_1 : k ≠ 1 := by
      intro h1'
      rw [h1', pow_one] at hk0
      exact hm_ne hk0
    refine ⟨k - 1, by omega, ?_, by rwa [Nat.sub_add_cancel (by omega)]⟩
    exact Nat.find_min h1 (by omega)
  obtain ⟨r, hr1, hrne, hrsucc⟩ := hEx
  have hnotle : ¬ (m ^ r ≤ ⊥) := fun h => hrne (le_bot_iff.mp h)
  have hex_s : ∃ s ∈ m ^ r, s ≠ 0 := by
    by_contra hno
    apply hnotle
    intro s hs
    by_contra hs0
    exact hno ⟨s, hs, hs0⟩
  obtain ⟨s, hs_mr, hs_ne⟩ := hex_s
  have hs_m : s ∈ m := Ideal.pow_le_self (by omega) hs_mr
  refine ⟨s, hs_m, hs_ne, fun b hb => ?_⟩
  have hsb : s * b ∈ m ^ (r + 1) := by
    rw [pow_succ]
    exact Ideal.mul_mem_mul hs_mr hb
  rw [hrsucc] at hsb
  exact hsb

/-! ### 3. Primary decomposition and finite-dimensional apolarity splitting -/

lemma homogeneousComponent_eq_zero_of_isHomogeneous {a b : ℕ} {p : MvPolynomial ι K}
    (hp : p.IsHomogeneous a) (hab : a ≠ b) :
    MvPolynomial.homogeneousComponent b p = 0 := by
  apply MvPolynomial.homogeneousComponent_eq_zero'
  intro α hα
  have h := hp (MvPolynomial.mem_support_iff.mp hα)
  rw [Finsupp.degree_apply]
  have h1 : ∑ i ∈ α.support, α i = Finsupp.weight (R := ℕ) (1 : ι → ℕ) α := by
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [h1, h]
  exact hab

/-- Homogenization of an affine ideal `J ⊂ R` containing `y₀ - 1`:
`homogIdeal J := {f ∈ R | ∀ j, homogeneousComponent j f ∈ J}`. -/
noncomputable def homogIdeal (J : Ideal (MvPolynomial ι K)) : Ideal (MvPolynomial ι K) where
  carrier := {f | ∀ j : ℕ, MvPolynomial.homogeneousComponent j f ∈ J}
  add_mem' := fun hf hg j => by
    rw [map_add]
    exact J.add_mem (hf j) (hg j)
  zero_mem' := fun j => by simp
  smul_mem' := fun g f hf j => by
    change MvPolynomial.homogeneousComponent j (g * f) ∈ J
    rw [← MvPolynomial.sum_homogeneousComponent g, ← MvPolynomial.sum_homogeneousComponent f]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, map_sum]
    refine Submodule.sum_mem J fun a _ => Submodule.sum_mem J fun b _ => ?_
    have hmul : (MvPolynomial.homogeneousComponent a g * MvPolynomial.homogeneousComponent b f).IsHomogeneous (a + b) :=
      (MvPolynomial.homogeneousComponent_isHomogeneous a g).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous b f)
    by_cases hab : a + b = j
    · subst hab
      rw [MvPolynomial.homogeneousComponent_eq_self hmul]
      exact J.mul_mem_left _ (hf b)
    · rw [homogeneousComponent_eq_zero_of_isHomogeneous hmul hab]
      exact J.zero_mem

lemma mem_homogIdeal_iff {J : Ideal (MvPolynomial ι K)} {f : MvPolynomial ι K} :
    f ∈ homogIdeal J ↔ ∀ j : ℕ, MvPolynomial.homogeneousComponent j f ∈ J := Iff.rfl

lemma homogIdeal_isHomogeneous (J : Ideal (MvPolynomial ι K)) :
    IsHomogeneousIdeal (homogIdeal J) := by
  intro f hf j k
  by_cases hkj : j = k
  · subst hkj
    rw [MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.homogeneousComponent_isHomogeneous j f)]
    exact hf j
  · rw [homogeneousComponent_eq_zero_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous j f) hkj]
    exact J.zero_mem

lemma homogIdeal_nzd [Fintype ι] [DecidableEq ι]
    {J : Ideal (MvPolynomial ι K)} {y₀ : MvPolynomial ι K}
    (hy₀ : y₀.IsHomogeneous 1) (hy₀J : y₀ - 1 ∈ J) :
    ∀ h : MvPolynomial ι K, y₀ * h ∈ homogIdeal J → h ∈ homogIdeal J := by
  intro h hh j
  have h1 : MvPolynomial.homogeneousComponent (j + 1) (y₀ * h) ∈ J := hh (j + 1)
  have hmul := homogeneousComponent_mul_linear hy₀ h (j + 1)
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_tsub_cancel_right] at hmul
  rw [hmul] at h1
  have h2 : (y₀ - 1) * MvPolynomial.homogeneousComponent j h ∈ J := J.mul_mem_right _ hy₀J
  have h3 : MvPolynomial.homogeneousComponent j h =
      y₀ * MvPolynomial.homogeneousComponent j h - (y₀ - 1) * MvPolynomial.homogeneousComponent j h := by
    ring
  rw [h3]
  exact J.sub_mem h1 h2

lemma homogIdeal_isSaturated [Fintype ι] [DecidableEq ι]
    {J : Ideal (MvPolynomial ι K)} {y₀ : MvPolynomial ι K}
    (hy₀ : y₀.IsHomogeneous 1) (hy₀J : y₀ - 1 ∈ J) :
    IsSaturated (homogIdeal J) := by
  have hnzd := homogIdeal_nzd hy₀ hy₀J
  intro h hsat
  choose t ht using hsat
  let M := Finset.univ.sup t
  let N := (Fintype.card ι) * M + 1
  have hy₀_eq : y₀ = ∑ a : ι, MvPolynomial.C (y₀.coeff (Finsupp.single a 1)) * MvPolynomial.X a := by
    ext α
    rw [MvPolynomial.coeff_sum]
    by_cases hα : α ∈ y₀.support
    · have hw : ∑ a : ι, α a = 1 := by
        rw [← finsupp_weight_one_eq_sum]
        exact hy₀ (MvPolynomial.mem_support_iff.mp hα)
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
    · have h0 : y₀.coeff α = 0 := MvPolynomial.notMem_support_iff.mp hα
      rw [h0]
      symm
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      split_ifs with h1
      · subst h1; simp [h0]
      · simp
  have hyN : y₀ ^ N * h ∈ homogIdeal J := by
    have hpow_mem : ∀ s : Finset ι,
        (∑ a ∈ s, MvPolynomial.C (y₀.coeff (Finsupp.single a 1)) * MvPolynomial.X a) ^
          (s.card * M + 1) * h ∈ homogIdeal J := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
        set A := MvPolynomial.C (y₀.coeff (Finsupp.single a 1)) * MvPolynomial.X a
        set B := ∑ b ∈ s, MvPolynomial.C (y₀.coeff (Finsupp.single b 1)) * MvPolynomial.X b
        rw [add_pow, Finset.sum_mul]
        refine Submodule.sum_mem _ fun i hi => ?_
        have hi_le : i ≤ (s.card + 1) * M + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        by_cases hAi : M ≤ i
        · have hti : t a ≤ i := le_trans (Finset.le_sup (f := t) (Finset.mem_univ a)) hAi
          have hXa : MvPolynomial.X a ^ i * h ∈ homogIdeal J := by
            have : i = (i - t a) + t a := (Nat.sub_add_cancel hti).symm
            rw [this, pow_add, mul_assoc]
            exact (homogIdeal J).mul_mem_left _ (ht a)
          have hA_pow : A ^ i = MvPolynomial.C (y₀.coeff (Finsupp.single a 1)) ^ i * MvPolynomial.X a ^ i :=
            mul_pow _ _ _
          let coeffC : MvPolynomial ι K :=
            MvPolynomial.C (y₀.coeff (Finsupp.single a 1)) ^ i *
              B ^ ((s.card + 1) * M + 1 - i) *
              (((s.card + 1) * M + 1).choose i : MvPolynomial ι K)
          have hrew : A ^ i * B ^ ((s.card + 1) * M + 1 - i) *
              (((s.card + 1) * M + 1).choose i : MvPolynomial ι K) * h =
              coeffC * (MvPolynomial.X a ^ i * h) := by
            dsimp only [coeffC]
            rw [hA_pow]
            ring
          rw [hrew]
          exact (homogIdeal J).mul_mem_left _ hXa
        · have hBi : s.card * M + 1 ≤ (s.card + 1) * M + 1 - i := by
            have : i < M := Nat.lt_of_not_ge hAi
            have hmul : (s.card + 1) * M = s.card * M + M := by ring
            omega
          have hB_pow : B ^ ((s.card + 1) * M + 1 - i) * h ∈ homogIdeal J := by
            have : (s.card + 1) * M + 1 - i =
                ((s.card + 1) * M + 1 - i - (s.card * M + 1)) + (s.card * M + 1) :=
              (Nat.sub_add_cancel hBi).symm
            rw [this, pow_add, mul_assoc]
            exact (homogIdeal J).mul_mem_left _ ih
          let coeffC : MvPolynomial ι K :=
            A ^ i * (((s.card + 1) * M + 1).choose i : MvPolynomial ι K)
          have hrew : A ^ i * B ^ ((s.card + 1) * M + 1 - i) *
              (((s.card + 1) * M + 1).choose i : MvPolynomial ι K) * h =
              coeffC * (B ^ ((s.card + 1) * M + 1 - i) * h) := by
            dsimp only [coeffC]
            ring
          rw [hrew]
          exact (homogIdeal J).mul_mem_left _ hB_pow
    have hfinal := hpow_mem Finset.univ
    rw [Finset.card_univ, ← hy₀_eq] at hfinal
    exact hfinal
  have hcancel : ∀ n : ℕ, y₀ ^ n * h ∈ homogIdeal J → h ∈ homogIdeal J := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hmem
      apply ih
      apply hnzd
      rwa [← mul_assoc, ← pow_succ']
  exact hcancel N hyN

lemma homogIdeal_sup_span_eq [Fintype ι] [DecidableEq ι]
    {J : Ideal (MvPolynomial ι K)} {y₀ : MvPolynomial ι K}
    (hy₀ : y₀.IsHomogeneous 1) (hy₀J : y₀ - 1 ∈ J) :
    homogIdeal J ⊔ Ideal.span ({y₀ - 1} : Set (MvPolynomial ι K)) = J := by
  apply le_antisymm
  · apply sup_le
    · intro f hf
      rw [← MvPolynomial.sum_homogeneousComponent f]
      exact Submodule.sum_mem J fun d _ => hf d
    · rwa [Ideal.span_singleton_le_iff_mem]
  · intro g hg
    let N := g.totalDegree
    let h : MvPolynomial ι K :=
      ∑ d ∈ Finset.range (N + 1), y₀ ^ (N - d) * MvPolynomial.homogeneousComponent d g
    have hh_homog : h.IsHomogeneous N := by
      apply MvPolynomial.IsHomogeneous.sum
      intro d hd
      have hdN : d ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      have h1 := (hy₀.pow (N - d)).mul (MvPolynomial.homogeneousComponent_isHomogeneous d g)
      simpa [one_mul, Nat.sub_add_cancel hdN] using h1
    have hdiff : h - g ∈ Ideal.span ({y₀ - 1} : Set (MvPolynomial ι K)) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      have hy1 : Ideal.Quotient.mk (Ideal.span ({y₀ - 1} : Set (MvPolynomial ι K))) y₀ = 1 := by
        rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
      simp only [h, map_sum, map_mul, map_pow, hy1, one_pow, one_mul]
      rw [← map_sum, MvPolynomial.sum_homogeneousComponent]
    have hh_memJ : h ∈ J := by
      have hdiffJ : h - g ∈ J := (Ideal.span_singleton_le_iff_mem J).mpr hy₀J hdiff
      have := J.add_mem hdiffJ hg
      simpa using this
    have hh_memH : h ∈ homogIdeal J := by
      intro j
      by_cases hj : N = j
      · subst hj
        rwa [MvPolynomial.homogeneousComponent_eq_self hh_homog]
      · rw [homogeneousComponent_eq_zero_of_isHomogeneous hh_homog hj]
        exact J.zero_mem
    have hg_eq : g = h - (h - g) := by ring
    rw [hg_eq]
    exact Submodule.sub_mem _ (Ideal.mem_sup_left hh_memH) (Ideal.mem_sup_right hdiff)

lemma isZeroDimScheme_homogIdeal_of_finiteDimensional [Fintype ι] [DecidableEq ι]
    {J : Ideal (MvPolynomial ι K)} {y₀ : MvPolynomial ι K}
    (hy₀ : y₀.IsHomogeneous 1) (hy₀J : y₀ - 1 ∈ J)
    (hJ_ne_top : J ≠ ⊤)
    [FiniteDimensional K (MvPolynomial ι K ⧸ J)] :
    IsZeroDimScheme (homogIdeal J) ∧
      schemeLen (homogIdeal J) = Module.finrank K (MvPolynomial ι K ⧸ J) := by
  have hnzd := homogIdeal_nzd hy₀ hy₀J
  have hhomog := homogIdeal_isHomogeneous J
  have hsat := homogIdeal_isSaturated hy₀ hy₀J
  have hsup := homogIdeal_sup_span_eq hy₀ hy₀J
  let A := MvPolynomial ι K ⧸ J
  let L := Module.finrank K A
  have hL_pos : 0 < L := by
    have _ : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr hJ_ne_top
    exact Module.finrank_pos
  let b := Module.finBasis K A
  choose lift hlift using fun i : Fin (Module.finrank K A) => Ideal.Quotient.mk_surjective (b i)
  let N := Finset.univ.sup (fun i => (lift i).totalDegree)
  have hev : ∀ j : ℕ, N ≤ j → hilbertFn (homogIdeal J) j = L := by
    intro j hj
    let mkJ : MvPolynomial.homogeneousSubmodule ι K j →ₗ[K] A :=
      (Ideal.Quotient.mkₐ K J).toLinearMap.comp (MvPolynomial.homogeneousSubmodule ι K j).subtype
    have hker : LinearMap.ker mkJ = idealDeg (homogIdeal J) j := by
      ext ⟨f, hf⟩
      change Ideal.Quotient.mk J f = 0 ↔ f ∈ homogIdeal J
      rw [Ideal.Quotient.eq_zero_iff_mem]
      constructor
      · intro hmem
        rw [← hsup] at hmem
        exact mem_ideal_of_mem_sup_span_sub_one hhomog hy₀ hnzd
          ((MvPolynomial.mem_homogeneousSubmodule j f).mp hf) hmem
      · intro hmem
        rw [← hsup]
        exact Ideal.mem_sup_left hmem
    have hsurj : Function.Surjective mkJ := by
      rw [← LinearMap.range_eq_top, eq_top_iff, ← b.span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hdeg : (lift i).totalDegree ≤ j :=
        le_trans (Finset.le_sup (f := fun i => (lift i).totalDegree) (Finset.mem_univ i)) hj
      let g : MvPolynomial ι K :=
        ∑ d ∈ Finset.range (j + 1), y₀ ^ (j - d) * MvPolynomial.homogeneousComponent d (lift i)
      have hg_homog : g.IsHomogeneous j := by
        apply MvPolynomial.IsHomogeneous.sum
        intro d hd
        have hdj : d ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
        have h1 := (hy₀.pow (j - d)).mul (MvPolynomial.homogeneousComponent_isHomogeneous d (lift i))
        simpa [one_mul, Nat.sub_add_cancel hdj] using h1
      refine ⟨⟨g, (MvPolynomial.mem_homogeneousSubmodule j g).mpr hg_homog⟩, ?_⟩
      change Ideal.Quotient.mk J g = b i
      have hy1 : Ideal.Quotient.mk J y₀ = 1 := by
        rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk J), ← map_sub]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hy₀J
      simp only [g, map_sum, map_mul, map_pow, hy1, one_pow, one_mul]
      rw [← map_sum]
      have hsum : ∑ d ∈ Finset.range (j + 1), MvPolynomial.homogeneousComponent d (lift i) = lift i := by
        conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent (lift i)]
        symm
        refine Finset.sum_subset (fun d hd => Finset.mem_range.mpr
          (Nat.lt_succ_of_le (le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)) hdeg))) ?_
        intro d _ hd
        have hgt : (lift i).totalDegree < d := by
          rw [Finset.mem_range] at hd
          omega
        exact MvPolynomial.homogeneousComponent_eq_zero d (lift i) hgt
      rw [hsum, hlift i]
    have hbij : Function.Bijective
        (Submodule.liftQ (idealDeg (homogIdeal J) j) mkJ (hker ▸ le_rfl)) := by
      refine ⟨?_, ?_⟩
      · rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hker, Submodule.mkQ_map_self]
      · intro a
        obtain ⟨x, rfl⟩ := hsurj a
        exact ⟨Submodule.Quotient.mk x, rfl⟩
    exact (LinearEquiv.ofBijective _ hbij).finrank_eq
  have hzd : IsZeroDimScheme (homogIdeal J) := ⟨hhomog, hsat, L, N, hL_pos, hev⟩
  exact ⟨hzd, schemeLen_eq_of_eventually hL_pos hev⟩

/-- Exposed degree-`d` apolar pairing `h, F ↦ constantCoeff (apolarAct h F)`. -/
@[expose] noncomputable def apolarPair (K : Type u) [Field K] (ι : Type v) [Fintype ι]
    [DecidableEq ι] (d : ℕ) :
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

lemma apolarPair_apply [Fintype ι] [DecidableEq ι] {d : ℕ}
    (h F : MvPolynomial.homogeneousSubmodule ι K d) :
    apolarPair K ι d h F = MvPolynomial.constantCoeff (apolarAct h.1 F.1) := rfl

lemma apolarPair_symm [Fintype ι] [DecidableEq ι] {d : ℕ}
    (h F : MvPolynomial.homogeneousSubmodule ι K d) :
    apolarPair K ι d h F = apolarPair K ι d F h := by
  simp only [apolarPair_apply]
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

lemma apolarPair_nondegenerate_right [Fintype ι] [DecidableEq ι] [CharZero K] {d : ℕ}
    (F : MvPolynomial.homogeneousSubmodule ι K d)
    (hzero : ∀ h : MvPolynomial.homogeneousSubmodule ι K d, apolarPair K ι d h F = 0) :
    F = 0 := by
  apply Subtype.ext
  apply apolarAct_eq_zero_of_all_deg_eq_zero ((MvPolynomial.mem_homogeneousSubmodule d F.1).mp F.2)
  intro h hh
  rw [apolarAct_eq_C_constantCoeff hh ((MvPolynomial.mem_homogeneousSubmodule d F.1).mp F.2)]
  have h0 := hzero ⟨h, (MvPolynomial.mem_homogeneousSubmodule d h).mpr hh⟩
  rw [apolarPair_apply] at h0
  rw [h0, map_zero]

/-- Finite-dimensional apolarity duality: for a finite family of ideals `I_q` and `I = ⨅ q, I_q`,
any homogeneous `F ∈ S_d` apolar to `I` splits as `F = ∑ q, F_q` with `F_q ∈ S_d` apolar to `I_q`. -/
theorem apolar_inf_split [Fintype ι] [DecidableEq ι] [CharZero K]
    {α : Type*} [Fintype α] [DecidableEq α]
    (comp : α → Ideal (MvPolynomial ι K)) (hcomp : ∀ q, IsHomogeneousIdeal (comp q))
    {d : ℕ} {F : MvPolynomial ι K} (hF : F ∈ MvPolynomial.homogeneousSubmodule ι K d)
    (hap : IsApolar (⨅ q, comp q) F) :
    ∃ Fcomp : α → MvPolynomial ι K,
      (∀ q, Fcomp q ∈ MvPolynomial.homogeneousSubmodule ι K d) ∧
      (∀ q, IsApolar (comp q) (Fcomp q)) ∧
      ∑ q, Fcomp q = F := by
  let V := MvPolynomial.homogeneousSubmodule ι K d
  let B := apolarPair K ι d
  have hB_right : ∀ y : V, (∀ x : V, B x y = 0) → y = 0 := apolarPair_nondegenerate_right
  let perp : Submodule K V → Submodule K V := fun W =>
    { carrier := {y | ∀ x ∈ W, B x y = 0}
      add_mem' := fun hy1 hy2 x hx => by rw [map_add, hy1 x hx, hy2 x hx, add_zero]
      zero_mem' := fun x _ => by simp
      smul_mem' := fun c y hy x hx => by rw [map_smul, hy x hx, smul_zero] }
  have hperp_dim : ∀ W : Submodule K V, Module.finrank K (perp W) + Module.finrank K W = Module.finrank K V := by
    intro W
    let Ψ : V →ₗ[K] Module.Dual K W :=
      { toFun := fun y =>
          { toFun := fun x => B x.1 y
            map_add' := fun x1 x2 => by simp
            map_smul' := fun c x => by simp }
        map_add' := fun y1 y2 => by ext x; simp
        map_smul' := fun c y => by ext x; simp }
    have hkerΨ : LinearMap.ker Ψ = perp W := by
      ext y
      rw [LinearMap.mem_ker, LinearMap.ext_iff]
      exact Subtype.forall
    let Ψfull : V →ₗ[K] Module.Dual K V := B.flip
    have hΨfull_inj : Function.Injective Ψfull := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      exact hB_right y fun x => by simpa [Ψfull] using LinearMap.congr_fun hy x
    have hΨfull_surj : Function.Surjective Ψfull := by
      have hfin : Module.finrank K (Module.Dual K V) = Module.finrank K V := Subspace.dual_finrank_eq
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin.symm).mp hΨfull_inj
    have hΨ_surj : Function.Surjective Ψ := by
      intro f
      obtain ⟨U, hU⟩ := Submodule.exists_isCompl W
      let g' : Module.Dual K V := f.comp (Submodule.projectionOnto W U hU)
      obtain ⟨y, hy⟩ := hΨfull_surj g'
      refine ⟨y, ?_⟩
      ext ⟨x, hx⟩
      have h1 : B x y = g' x := by simpa [Ψfull] using LinearMap.congr_fun hy x
      change B x y = f ⟨x, hx⟩
      rw [h1]
      simp [g', Submodule.projectionOnto_apply_left hU ⟨x, hx⟩]
    have hrn := LinearMap.finrank_range_add_finrank_ker Ψ
    have hWdual : Module.finrank K (Module.Dual K W) = Module.finrank K W := by
      convert Subspace.dual_finrank_eq (K := K) (V := W)
    rw [LinearMap.range_eq_top.mpr hΨ_surj, finrank_top, hWdual, hkerΨ] at hrn
    omega
  have hperp_perp : ∀ W : Submodule K V, perp (perp W) = W := by
    intro W
    have hle : W ≤ perp (perp W) := by
      intro x hx y hy
      rw [apolarPair_symm]
      exact hy x hx
    symm
    apply Submodule.eq_of_le_of_finrank_eq hle
    have h1 := hperp_dim W
    have h2 := hperp_dim (perp W)
    omega
  have hperp_iInf : ∀ W : α → Submodule K V, perp (⨅ q, W q) = ⨆ q, perp (W q) := by
    intro W
    have h1 : perp (⨆ q, perp (W q)) = ⨅ q, W q := by
      ext x
      simp only [perp, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
        Set.mem_ofPred_eq, Submodule.mem_iInf]
      constructor
      · intro hx q
        rw [← hperp_perp (W q)]
        intro y hy
        exact hx y (Submodule.mem_iSup_of_mem q hy)
      · intro hx y hy
        refine Submodule.iSup_induction' (p := fun q => perp (W q))
          (motive := fun y _ => B y x = 0)
          (fun q z hz => by
            rw [apolarPair_symm]
            exact hz x (hx q))
          (by simp)
          (fun z1 z2 _ _ h1 h2 => by rw [map_add, LinearMap.add_apply, h1, h2, add_zero])
          hy
    rw [← h1, hperp_perp]
  have hinf_deg : idealDeg (⨅ q, comp q) d = ⨅ q, idealDeg (comp q) d := by
    ext ⟨g, hg⟩
    simp [idealDeg, Submodule.mem_iInf]
  have hF_mem : (⟨F, hF⟩ : V) ∈ perp (⨅ q, idealDeg (comp q) d) := by
    intro ⟨g, hg⟩ hgmem
    rw [← hinf_deg] at hgmem
    rw [apolarPair_apply, hap g hgmem, map_zero]
  rw [hperp_iInf] at hF_mem
  have hmem_sum : ∃ f : α → V, (∀ q, f q ∈ perp (idealDeg (comp q) d)) ∧ ∑ q, f q = ⟨F, hF⟩ := by
    refine Submodule.iSup_induction' (p := fun q => perp (idealDeg (comp q) d))
      (motive := fun x _ => ∃ f : α → V, (∀ q, f q ∈ perp (idealDeg (comp q) d)) ∧ ∑ q, f q = x)
      (fun q z hz => ⟨fun r => if r = q then z else 0,
        fun r => by dsimp only; by_cases h : r = q <;> simp [h, hz],
        by simp⟩)
      ⟨fun _ => 0, fun _ => Submodule.zero_mem _, by simp⟩
      (fun x1 x2 _ _ ⟨f1, hf1, hs1⟩ ⟨f2, hf2, hs2⟩ =>
        ⟨fun q => f1 q + f2 q, fun q => Submodule.add_mem _ (hf1 q) (hf2 q),
          by rw [Finset.sum_add_distrib, hs1, hs2]⟩)
      hF_mem
  obtain ⟨f, hf_perp, hf_sum⟩ := hmem_sum
  refine ⟨fun q => (f q).1, fun q => (f q).2, fun q => ?_, ?_⟩
  · rw [isApolar_iff_deg (hcomp q) ((MvPolynomial.mem_homogeneousSubmodule d _).mp (f q).2)]
    intro g hg_mem hg_hom
    have hgV : (⟨g, (MvPolynomial.mem_homogeneousSubmodule d g).mpr hg_hom⟩ : V) ∈
        idealDeg (comp q) d := hg_mem
    have h0 : B ⟨g, (MvPolynomial.mem_homogeneousSubmodule d g).mpr hg_hom⟩ (f q) = 0 :=
      hf_perp q _ hgV
    rw [apolarAct_eq_C_constantCoeff hg_hom ((MvPolynomial.mem_homogeneousSubmodule d _).mp (f q).2)]
    rw [apolarPair_apply] at h0
    rw [h0, map_zero]
  · have h := congrArg Subtype.val hf_sum
    simpa [AddSubmonoidClass.coe_finsetSum] using h

/-- Primary decomposition of any `0`-dimensional scheme `I ⊂ K[ι]` over an algebraically closed
field of characteristic `0`. -/
theorem exists_primary_decomp [Fintype ι] [DecidableEq ι] [CharZero K] [IsAlgClosed K]
    {I : Ideal (MvPolynomial ι K)} (hI : IsZeroDimScheme I) :
    ∃ (n : ℕ) (pt : Fin n → (ι → K)) (comp : Fin n → Ideal (MvPolynomial ι K)),
      PairwiseNonProp pt ∧
      (∀ q, IsLocalSchemeAt (comp q) (pt q)) ∧
      I = ⨅ q, comp q ∧
      ∑ q, schemeLen (comp q) = schemeLen I ∧
      (∀ w, InSupport I w ↔ ∃ q, ∃ c : K, c ≠ 0 ∧ w = c • pt q) := by
  obtain ⟨⟨z₀, hz₀_mem⟩, _, hz₀_nzd⟩ :=
    exists_linear_nzd hI.2.1 (isZeroDimScheme_ne_top hI) ∅ (by simp)
  have hz₀ : z₀.IsHomogeneous 1 := (MvPolynomial.mem_homogeneousSubmodule 1 z₀).mp hz₀_mem
  let Jz := I ⊔ Ideal.span ({z₀ - 1} : Set (MvPolynomial ι K))
  let B := MvPolynomial ι K ⧸ Jz
  have hfin_eq : Module.finrank K B = schemeLen I := dehomog_finrank_eq_schemeLen hI hz₀ hz₀_nzd
  have hpos : 0 < schemeLen I := (schemeLen_pos hI).1
  have _ : FiniteDimensional K B := Module.finite_of_finrank_pos (hfin_eq.symm ▸ hpos)
  have _ : IsArtinianRing B := isArtinianRing_of_finiteDimensional (K := K)
  let MaxSet : Set (Ideal B) := {M | M.IsMaximal}
  have hMax_fin : MaxSet.Finite := by
    have hinj : Function.Injective (fun M : MaxSet => (⟨M.1, M.2.isPrime⟩ : PrimeSpectrum B)) := by
      intro M1 M2 h
      exact Subtype.ext (congrArg PrimeSpectrum.asIdeal h)
    exact Set.finite_coe_iff.mp (Finite.of_injective _ hinj)
  let _ : Fintype MaxSet := hMax_fin.fintype
  let eFin : MaxSet ≃ Fin (Fintype.card MaxSet) := Fintype.equivFin MaxSet
  let n := Fintype.card MaxSet
  let maxId : Fin n → Ideal B := fun q => (eFin.symm q).1
  have hmaxId_max : ∀ q, (maxId q).IsMaximal := fun q => (eFin.symm q).2
  have hmaxId_inj : Function.Injective maxId := by
    intro q1 q2 h
    exact eFin.symm.injective (Subtype.ext h)
  have hjac_eq : Ideal.jacobson (⊥ : Ideal B) = ⨅ q, maxId q := by
    rw [Ideal.jacobson]
    apply le_antisymm
    · refine le_iInf fun q => sInf_le ⟨bot_le, hmaxId_max q⟩
    · refine le_sInf fun M ⟨_, hMmax⟩ => ?_
      exact iInf_le_of_le (eFin ⟨M, hMmax⟩) (by simp [maxId])
  obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := B)
  rw [hjac_eq] at hN
  let Q : Fin n → Ideal B := fun q => (maxId q) ^ N
  have hmax_coprime : Pairwise (fun q1 q2 => IsCoprime (maxId q1) (maxId q2)) := by
    intro q1 q2 hne
    rw [Ideal.isCoprime_iff_sup_eq]
    exact Ideal.IsMaximal.coprime_of_ne (hmaxId_max q1) (hmaxId_max q2) (fun h => hne (hmaxId_inj h))
  have hQ_coprime : Pairwise (fun q1 q2 => IsCoprime (Q q1) (Q q2)) :=
    fun _ _ hne => (hmax_coprime hne).pow
  have hQ_iInf : (⨅ q, Q q) = ⊥ := by
    have hinf_prod : (⨅ q : Fin n, Q q) = ∏ q : Fin n, Q q := by
      have h := Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := (Finset.univ : Finset (Fin n)))
        (fun q1 _ q2 _ hne => hQ_coprime hne)
      simpa using h.symm
    have hmax_inf_prod : (⨅ q : Fin n, maxId q) = ∏ q : Fin n, maxId q := by
      have h := Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := (Finset.univ : Finset (Fin n)))
        (fun q1 _ q2 _ hne => hmax_coprime hne)
      simpa using h.symm
    rw [hinf_prod]
    have hprod_pow : (∏ q : Fin n, (maxId q) ^ N) = (∏ q : Fin n, maxId q) ^ N :=
      Finset.prod_pow Finset.univ N maxId
    rw [hprod_pow, ← hmax_inf_prod, hN]
    rfl
  let eCRT_ring : (B ⧸ (⨅ q, Q q)) ≃+* (∀ q, B ⧸ Q q) :=
    Ideal.quotientInfRingEquivPiQuotient Q hQ_coprime
  let eCRT_lin : B ≃ₗ[K] (∀ q, B ⧸ Q q) :=
    { toFun := fun b q => Ideal.Quotient.mk (Q q) b
      map_add' := fun b1 b2 => by ext q; simp
      map_smul' := fun c b => by
        ext q
        exact map_smul (Ideal.Quotient.mkₐ K (Q q)) c b
      invFun := fun f =>
        ((Ideal.quotEquivOfEq hQ_iInf).trans (RingEquiv.quotientBot B)) (eCRT_ring.symm f)
      left_inv := fun b => by
        dsimp only
        have hmk : (fun q => Ideal.Quotient.mk (Q q) b) = eCRT_ring (Ideal.Quotient.mk (⨅ q, Q q) b) := by
          ext q
          exact (Ideal.quotientInfRingEquivPiQuotient_mk_apply hQ_coprime b q).symm
        rw [hmk, eCRT_ring.symm_apply_apply]
        rfl
      right_inv := fun f => by
        dsimp only
        have h1 : ∀ x : B ⧸ (⨅ q, Q q),
            (fun q => Ideal.Quotient.mk (Q q)
              (((Ideal.quotEquivOfEq hQ_iInf).trans (RingEquiv.quotientBot B)) x)) = eCRT_ring x := by
          intro x
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
          ext q
          exact (Ideal.quotientInfRingEquivPiQuotient_mk_apply hQ_coprime b q).symm
        rw [h1, eCRT_ring.apply_symm_apply] }
  have hsum_finrank : ∑ q : Fin n, Module.finrank K (B ⧸ Q q) = schemeLen I := by
    have h1 := eCRT_lin.finrank_eq
    rw [hfin_eq, Module.finrank_pi_fintype] at h1
    exact h1.symm
  have hφ_ex : ∀ q : Fin n, ∃ φ : B →ₐ[K] K, RingHom.ker φ.toRingHom = maxId q :=
    fun q => algHom_of_isMaximal_of_isAlgClosed (K := K) (maxId q)
  choose φ hφker using hφ_ex
  let pt : Fin n → (ι → K) := fun q a => φ q (Ideal.Quotient.mk Jz (MvPolynomial.X a))
  have hφeval : ∀ q f, φ q (Ideal.Quotient.mk Jz f) = MvPolynomial.eval (pt q) f :=
    fun q => algHom_eq_eval_mvPolynomial Jz (φ q)
  have hpt_z0 : ∀ q, MvPolynomial.eval (pt q) z₀ = 1 := by
    intro q
    have hz1 : Ideal.Quotient.mk Jz z₀ = 1 := by
      rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk Jz), ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
    rw [← hφeval, hz1, map_one]
  have hpt_nonprop : PairwiseNonProp pt := by
    refine ⟨fun q h0 => ?_, fun q1 q2 hne c heq => ?_⟩
    · have h1 := hpt_z0 q
      rw [h0, eval_homogeneous_one_zero z₀ hz₀] at h1
      exact zero_ne_one h1
    · have hc1 : c = 1 := by
        have h1 := hpt_z0 q1
        rw [heq, eval_homogeneous_smul c (pt q2) z₀ hz₀, pow_one, hpt_z0 q2, mul_one] at h1
        exact h1
      have hpteq : pt q1 = pt q2 := by simp [heq, hc1]
      have hmeq : maxId q1 = maxId q2 := by
        rw [← hφker q1, ← hφker q2]
        ext b
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective b
        simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hφeval, hpteq]
      exact hne (hmaxId_inj hmeq)
  let Jq : Fin n → Ideal (MvPolynomial ι K) := fun q => Ideal.comap (Ideal.Quotient.mk Jz) (Q q)
  let comp : Fin n → Ideal (MvPolynomial ι K) := fun q => homogIdeal (Jq q)
  have hJz_le_Jq : ∀ q, Jz ≤ Jq q := fun q f hf => by
    change Ideal.Quotient.mk Jz f ∈ Q q
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf]
    exact (Q q).zero_mem
  have hz0_mem_Jq : ∀ q, z₀ - 1 ∈ Jq q := fun q =>
    hJz_le_Jq q (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
  have hJq_equiv : ∀ q, (MvPolynomial ι K ⧸ Jq q) ≃ₗ[K] (B ⧸ Q q) := by
    intro q
    let f : MvPolynomial ι K →ₐ[K] (B ⧸ Q q) :=
      (Ideal.Quotient.mkₐ K (Q q)).comp (Ideal.Quotient.mkₐ K Jz)
    have hsurj : Function.Surjective f :=
      Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
    have hker : LinearMap.ker f.toLinearMap = (Jq q).restrictScalars K := by
      ext g
      change Ideal.Quotient.mk (Q q) (Ideal.Quotient.mk Jz g) = 0 ↔ Ideal.Quotient.mk Jz g ∈ Q q
      exact Ideal.Quotient.eq_zero_iff_mem
    exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
      (LinearMap.quotKerEquivOfSurjective f.toLinearMap hsurj)
  have hQ_le_max : ∀ q, Q q ≤ maxId q := by
    intro q
    by_cases hN0 : N = 0
    · exfalso
      have htop : (⨅ q, maxId q) ^ N = (⊤ : Ideal B) := by
        rw [hN0, Submodule.pow_zero, Ideal.one_eq_top]
      have h1mem : (1 : B) ∈ (⊥ : Ideal B) := by
        change (1 : B) ∈ (0 : Ideal B)
        rw [← hN, htop]
        exact Submodule.mem_top
      exact (hmaxId_max q).ne_top ((Ideal.eq_top_iff_one _).mpr (Ideal.mem_bot.mp h1mem ▸ (maxId q).zero_mem))
    · exact Ideal.pow_le_self hN0
  have hJq_ne_top : ∀ q, Jq q ≠ ⊤ := by
    intro q htop
    have h1 : (1 : B) ∈ Q q := by
      have : (1 : MvPolynomial ι K) ∈ Jq q := htop ▸ Submodule.mem_top
      simpa [Jq] using this
    exact (hmaxId_max q).ne_top ((Ideal.eq_top_iff_one _).mpr (hQ_le_max q h1))
  have hcomp_zd_len : ∀ q, IsZeroDimScheme (comp q) ∧ schemeLen (comp q) = Module.finrank K (B ⧸ Q q) := by
    intro q
    have _ : FiniteDimensional K (MvPolynomial ι K ⧸ Jq q) :=
      (hJq_equiv q).symm.finiteDimensional
    have h := isZeroDimScheme_homogIdeal_of_finiteDimensional hz₀ (hz0_mem_Jq q) (hJq_ne_top q)
    exact ⟨h.1, h.2.trans (hJq_equiv q).finrank_eq⟩
  have hI_eq : I = ⨅ q, comp q := by
    ext f
    simp only [Ideal.mem_iInf, comp, mem_homogIdeal_iff, Jq, Ideal.mem_comap]
    constructor
    · intro hf q j
      have hj : MvPolynomial.homogeneousComponent j f ∈ I := hI.1 f hf j
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left hj)]
      exact (Q q).zero_mem
    · intro hf
      rw [← MvPolynomial.sum_homogeneousComponent f]
      refine Submodule.sum_mem I fun j _ => ?_
      have hmem_inf : Ideal.Quotient.mk Jz (MvPolynomial.homogeneousComponent j f) ∈ ⨅ q, Q q :=
        Ideal.mem_iInf.mpr fun q => hf q j
      rw [hQ_iInf] at hmem_inf
      have hmemJz : MvPolynomial.homogeneousComponent j f ∈ Jz :=
        Ideal.Quotient.eq_zero_iff_mem.mp hmem_inf
      exact mem_ideal_of_mem_sup_span_sub_one hI.1 hz₀ hz₀_nzd
        (MvPolynomial.homogeneousComponent_isHomogeneous j f) hmemJz
  have haeval_eq : ∀ (w : ι → K) (f : MvPolynomial ι K), MvPolynomial.aeval w f = MvPolynomial.eval w f :=
    fun w f => by simp [MvPolynomial.aeval_def, MvPolynomial.eval_eq']
  have hcomp_local : ∀ q, IsLocalSchemeAt (comp q) (pt q) := by
    intro q
    refine ⟨(hcomp_zd_len q).1, fun w => ⟨?_, ?_⟩⟩
    · intro hw
      have hwI : InSupport I w := by
        refine ⟨hw.1, fun f hf => hw.2 f ?_⟩
        rw [hI_eq] at hf
        exact Ideal.mem_iInf.mp hf q
      have hwz : MvPolynomial.eval w z₀ ≠ 0 := eval_nzd_ne_zero_of_inSupport hI hz₀ hz₀_nzd hwI
      let c := MvPolynomial.eval w z₀
      let w' : ι → K := c⁻¹ • w
      have hw'_z0 : MvPolynomial.eval w' z₀ = 1 := by
        rw [eval_homogeneous_smul c⁻¹ w z₀ hz₀, pow_one]
        exact inv_mul_cancel₀ hwz
      have hw'_comp : ∀ f ∈ comp q, MvPolynomial.eval w' f = 0 := by
        intro f hf
        rw [← MvPolynomial.sum_homogeneousComponent f, map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [eval_homogeneous_smul c⁻¹ w _ (MvPolynomial.homogeneousComponent_isHomogeneous j f)]
        rw [hw.2 _ ((hcomp_zd_len q).1.1 f hf j), mul_zero]
      have hw'_Jq : ∀ f ∈ Jq q, MvPolynomial.eval w' f = 0 := by
        intro f hf
        rw [← homogIdeal_sup_span_eq hz₀ (hz0_mem_Jq q)] at hf
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hf
        rw [map_add, hw'_comp a ha, zero_add]
        rw [Ideal.mem_span_singleton] at hb
        obtain ⟨g, rfl⟩ := hb
        simp [hw'_z0]
      have hJz_ker : Jz ≤ RingHom.ker (MvPolynomial.aeval w').toRingHom := fun f hf => by
        change MvPolynomial.aeval w' f = 0
        rw [haeval_eq]
        exact hw'_Jq f (hJz_le_Jq q hf)
      let evW : B →ₐ[K] K := Ideal.Quotient.liftₐ Jz (MvPolynomial.aeval w') fun f hf => hJz_ker hf
      have hevW_mk : ∀ f, evW (Ideal.Quotient.mk Jz f) = MvPolynomial.eval w' f := fun f => by
        change MvPolynomial.aeval w' f = MvPolynomial.eval w' f
        exact haeval_eq w' f
      have hQ_le_ker : Q q ≤ RingHom.ker evW.toRingHom := by
        intro b hb
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective b
        change evW (Ideal.Quotient.mk Jz f) = 0
        rw [hevW_mk]
        exact hw'_Jq f hb
      have hker_max : (RingHom.ker evW.toRingHom).IsMaximal :=
        RingHom.ker_isMaximal_of_surjective evW.toRingHom fun r =>
          ⟨Ideal.Quotient.mk Jz (MvPolynomial.C r), by
            change evW (Ideal.Quotient.mk Jz (MvPolynomial.C r)) = r
            rw [hevW_mk, MvPolynomial.eval_C]⟩
      have hmax_le_ker : maxId q ≤ RingHom.ker evW.toRingHom :=
        hker_max.isPrime.le_of_pow_le hQ_le_ker
      have hker_eq : maxId q = RingHom.ker evW.toRingHom :=
        (hmaxId_max q).eq_of_le hker_max.ne_top hmax_le_ker
      have hw'_eq : w' = pt q := by
        funext a
        have hmem : Ideal.Quotient.mk Jz (MvPolynomial.X a - MvPolynomial.C (pt q a)) ∈ maxId q := by
          rw [← hφker q]
          change φ q (Ideal.Quotient.mk Jz (MvPolynomial.X a - MvPolynomial.C (pt q a))) = 0
          rw [hφeval]
          simp
        rw [hker_eq] at hmem
        change evW (Ideal.Quotient.mk Jz (MvPolynomial.X a - MvPolynomial.C (pt q a))) = 0 at hmem
        rw [hevW_mk] at hmem
        simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at hmem
        exact hmem
      refine ⟨c, hwz, ?_⟩
      ext a
      have h1 := congrFun hw'_eq a
      simp only [w', Pi.smul_apply, smul_eq_mul] at h1 ⊢
      rw [← h1, mul_inv_cancel_left₀ hwz]
    · rintro ⟨c, hcne, rfl⟩
      refine ⟨fun h0 => hpt_nonprop.1 q (by
        have := congrArg (fun x => c⁻¹ • x) h0
        simpa [inv_smul_smul₀ hcne] using this), fun f hf => ?_⟩
      rw [← MvPolynomial.sum_homogeneousComponent f, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [eval_homogeneous_smul c (pt q) _ (MvPolynomial.homogeneousComponent_isHomogeneous j f)]
      have hmemQ : Ideal.Quotient.mk Jz (MvPolynomial.homogeneousComponent j f) ∈ Q q := hf j
      have hmemM : Ideal.Quotient.mk Jz (MvPolynomial.homogeneousComponent j f) ∈ maxId q :=
        hQ_le_max q hmemQ
      rw [← hφker q] at hmemM
      have h0 : MvPolynomial.eval (pt q) (MvPolynomial.homogeneousComponent j f) = 0 := by
        rw [← hφeval]; exact hmemM
      rw [h0, mul_zero]
  have hsupp_I : ∀ w, InSupport I w ↔ ∃ q, ∃ c : K, c ≠ 0 ∧ w = c • pt q := by
    intro w
    constructor
    · intro hw
      have hwz : MvPolynomial.eval w z₀ ≠ 0 := eval_nzd_ne_zero_of_inSupport hI hz₀ hz₀_nzd hw
      let c := MvPolynomial.eval w z₀
      let w' := c⁻¹ • w
      have hw'_z0 : MvPolynomial.eval w' z₀ = 1 := by
        rw [eval_homogeneous_smul c⁻¹ w z₀ hz₀, pow_one]
        exact inv_mul_cancel₀ hwz
      have hJz_ker : Jz ≤ RingHom.ker (MvPolynomial.aeval w').toRingHom := by
        apply sup_le
        · intro f hf
          change MvPolynomial.aeval w' f = 0
          rw [haeval_eq]
          rw [← MvPolynomial.sum_homogeneousComponent f, map_sum]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [eval_homogeneous_smul c⁻¹ w _ (MvPolynomial.homogeneousComponent_isHomogeneous j f),
            hw.2 _ (hI.1 f hf j), mul_zero]
        · rw [Ideal.span_singleton_le_iff_mem]
          change MvPolynomial.aeval w' (z₀ - 1) = 0
          rw [haeval_eq, map_sub, map_one, hw'_z0, sub_self]
      let evW : B →ₐ[K] K := Ideal.Quotient.liftₐ Jz (MvPolynomial.aeval w') fun f hf => hJz_ker hf
      have hevW_mk : ∀ f, evW (Ideal.Quotient.mk Jz f) = MvPolynomial.eval w' f := fun f => by
        change MvPolynomial.aeval w' f = MvPolynomial.eval w' f
        exact haeval_eq w' f
      have hker_max : (RingHom.ker evW.toRingHom).IsMaximal :=
        RingHom.ker_isMaximal_of_surjective evW.toRingHom fun r =>
          ⟨Ideal.Quotient.mk Jz (MvPolynomial.C r), by
            change evW (Ideal.Quotient.mk Jz (MvPolynomial.C r)) = r
            rw [hevW_mk, MvPolynomial.eval_C]⟩
      let q : Fin n := eFin ⟨RingHom.ker evW.toRingHom, hker_max⟩
      have hq_eq : maxId q = RingHom.ker evW.toRingHom := by simp [q, maxId]
      have hw'_eq : w' = pt q := by
        funext a
        have hmem : Ideal.Quotient.mk Jz (MvPolynomial.X a - MvPolynomial.C (pt q a)) ∈ maxId q := by
          rw [← hφker q]
          change φ q (Ideal.Quotient.mk Jz (MvPolynomial.X a - MvPolynomial.C (pt q a))) = 0
          rw [hφeval]; simp
        rw [hq_eq] at hmem
        change evW (Ideal.Quotient.mk Jz (MvPolynomial.X a - MvPolynomial.C (pt q a))) = 0 at hmem
        rw [hevW_mk] at hmem
        simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at hmem
        exact hmem
      refine ⟨q, c, hwz, ?_⟩
      ext a
      have h1 := congrFun hw'_eq a
      simp only [w', Pi.smul_apply, smul_eq_mul] at h1 ⊢
      rw [← h1, mul_inv_cancel_left₀ hwz]
    · rintro ⟨q, c, hcne, rfl⟩
      have hloc_q := (hcomp_local q).2 (c • pt q) |>.mpr ⟨c, hcne, rfl⟩
      refine ⟨hloc_q.1, fun f hf => hloc_q.2 f ?_⟩
      rw [hI_eq] at hf
      exact Ideal.mem_iInf.mp hf q
  refine ⟨n, pt, comp, hpt_nonprop, hcomp_local, hI_eq, ?_, hsupp_I⟩
  rw [← hsum_finrank]
  exact Finset.sum_congr rfl fun q _ => (hcomp_zd_len q).2

/-- Given any `0`-dimensional scheme `I` apolar to `formF 3 L` with `schemeLen I ≤ k * (m + 2)`,
construct a `CubicDecomp K m L` by taking its primary decomposition, splitting `formF 3 L`, and
dropping zero-form components. -/
theorem exists_cubicDecomp_of_apolar [CharZero K] [IsAlgClosed K]
    {k m : ℕ} {L : Fin k → Fin 2 → K}
    {I : Ideal (MvPolynomial (VarIdx k m) K)} (hI : IsZeroDimScheme I)
    (hap : IsApolar I (formF (m := m) 3 L))
    (hlen : schemeLen I ≤ k * (m + 2)) :
    ∃ (D : CubicDecomp K m L),
      I ≤ ⨅ q : D.idx, D.comp q ∧
      ∑ q : D.idx, schemeLen (D.comp q) ≤ schemeLen I ∧
      (∀ q : D.idx, InSupport I (D.pt q)) ∧
      (∑ q : D.idx, schemeLen (D.comp q) = schemeLen I →
        I = ⨅ q : D.idx, D.comp q ∧
        ∀ w, InSupport I w ↔ ∃ q : D.idx, ∃ c : K, c ≠ 0 ∧ w = c • D.pt q) := by
  classical
  obtain ⟨n, pt, comp, hnonprop, hlocal, hI_eq, hsum_len, hsupp_I⟩ := exists_primary_decomp hI
  have hF3_homog : formF (m := m) 3 L ∈ MvPolynomial.homogeneousSubmodule (VarIdx k m) K 3 := by
    rw [MvPolynomial.mem_homogeneousSubmodule]
    apply MvPolynomial.IsHomogeneous.sum
    intro r _
    have hL1 : (linForm (k := k) (m := m) (L r)).IsHomogeneous 1 := by
      unfold linForm
      exact ((MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X _ _)).add
        ((MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X _ _))
    have hQ2 : (quadBlock (K := K) (k := k) (m := m) r).IsHomogeneous 2 := by
      unfold quadBlock
      apply MvPolynomial.IsHomogeneous.sum
      intro i _
      simpa using (MvPolynomial.isHomogeneous_X K (Sum.inr (r, i))).pow 2
    simpa using (hL1.pow 1).mul hQ2
  have hap' : IsApolar (⨅ q, comp q) (formF (m := m) 3 L) := hI_eq ▸ hap
  obtain ⟨Fcomp, hFhom, hFap, hFsum⟩ :=
    apolar_inf_split comp (fun q => (hlocal q).1.1) hF3_homog hap'
  let S : Type := {q : Fin n // Fcomp q ≠ 0}
  have hsum_S : ∑ q : S, Fcomp q.1 = formF (m := m) 3 L := by
    rw [← hFsum]
    have hsub : ∑ q ∈ Finset.univ.filter (fun q : Fin n => Fcomp q ≠ 0), Fcomp q =
        ∑ q : S, Fcomp q.1 :=
      Finset.sum_subtype (Finset.univ.filter (fun q : Fin n => Fcomp q ≠ 0))
        (fun q => by simp) Fcomp
    rw [← hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs with h
    · rfl
    · exact (not_not.mp h).symm
  have hlen_S : ∑ q : S, schemeLen (comp q.1) ≤ schemeLen I := by
    rw [← hsum_len]
    have hsub : ∑ q ∈ Finset.univ.filter (fun q : Fin n => Fcomp q ≠ 0), schemeLen (comp q) =
        ∑ q : S, schemeLen (comp q.1) :=
      Finset.sum_subtype (Finset.univ.filter (fun q : Fin n => Fcomp q ≠ 0))
        (fun q => by simp) (fun q => schemeLen (comp q))
    rw [← hsub]
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  let D : CubicDecomp K m L :=
    { idx := S
      pt := fun q => pt q.1
      pt_nonprop := ⟨fun q => hnonprop.1 q.1, fun q1 q2 hne =>
        hnonprop.2 q1.1 q2.1 (fun h => hne (Subtype.ext h))⟩
      comp := fun q => comp q.1
      comp_local := fun q => hlocal q.1
      Fcomp := fun q => Fcomp q.1
      Fcomp_homog := fun q => hFhom q.1
      Fcomp_apolar := fun q => hFap q.1
      Fcomp_ne_zero := fun q => q.2
      Fcomp_sum := hsum_S
      total_len_le := le_trans hlen_S hlen }
  refine ⟨D, ?_, hlen_S, ?_, ?_⟩
  · rw [hI_eq]
    exact le_iInf fun q => iInf_le comp q.1
  · intro q
    exact (hsupp_I (pt q.1)).mpr ⟨q.1, 1, one_ne_zero, by simp⟩
  · intro heq
    have hall : ∀ q : Fin n, Fcomp q ≠ 0 := by
      intro q hq0
      have hpos_q : 0 < schemeLen (comp q) := (schemeLen_pos (hlocal q).1).1
      have hlt : ∑ r ∈ Finset.univ.filter (fun r : Fin n => Fcomp r ≠ 0), schemeLen (comp r) <
          ∑ r : Fin n, schemeLen (comp r) := by
        apply Finset.sum_lt_sum_of_subset (Finset.filter_subset _ _)
          (Finset.mem_univ q) (by simp [hq0]) hpos_q (fun _ _ _ => Nat.zero_le _)
      rw [hsum_len] at hlt
      have hsub_eq : ∑ r ∈ Finset.univ.filter (fun r : Fin n => Fcomp r ≠ 0), schemeLen (comp r) =
          ∑ r : S, schemeLen (comp r.1) :=
        Finset.sum_subtype (Finset.univ.filter (fun r : Fin n => Fcomp r ≠ 0))
          (fun _ => by simp) (fun r => schemeLen (comp r))
      rw [hsub_eq] at hlt
      change ∑ r : D.idx, schemeLen (D.comp r) < schemeLen I at hlt
      omega
    have hI_D : I = ⨅ q : D.idx, D.comp q := by
      rw [hI_eq]
      apply le_antisymm
      · exact le_iInf fun q => iInf_le comp q.1
      · exact le_iInf fun q => iInf_le (fun r : S => comp r.1) ⟨q, hall q⟩
    refine ⟨hI_D, fun w => ?_⟩
    rw [hsupp_I]
    exact ⟨fun ⟨q, c, hc, hw⟩ => ⟨⟨q, hall q⟩, c, hc, hw⟩, fun ⟨q, c, hc, hw⟩ => ⟨q.1, c, hc, hw⟩⟩

end LocalRingAndPrimaryDecomp

end Apolar071

end
