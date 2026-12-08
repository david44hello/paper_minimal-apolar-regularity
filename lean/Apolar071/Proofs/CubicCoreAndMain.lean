/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Apolar071.Defs.Counterexample
public import Apolar071.Proofs.ArtinianDualityAndReduction
public import Apolar071.Proofs.CoreAlgebraicLemmas
public import Apolar071.Proofs.CubicLemmas
public import Apolar071.Proofs.LocalRingAndPrimaryDecomp
public import Apolar071.Proofs.NaturalSchemeAndSharpness

/-!
# Core Cubic Lemmas and Proof of Theorem 1.1 (Lane A2)

Proofs of Lemmas 3.1--3.5 (delegating to `CubicLemmas`) and Theorem 1.1:
- Step 1 (`cubic_step1_support_forcing`): support forcing `S ⊆ A` and `H_U(F_{p_s}) ≠ 0`;
- Steps 2--3 (`cubic_step2_3_no_offline`): exact length lower bound `k(m + 2)`, target bijection,
  direct sum `U = ⨁ V_q`, and elimination of off-line components `B = ∅`;
- Step 4 (`cubic_step4_block_gorenstein`): exact block decomposition `V_s = U_s`, `len = m + 2`,
  `H_U(F_s) = 2 L_s Q_s`, `Π_{0,3}(F_s) = 0`, and local Artinian Gorenstein `(1, m, 1)`;
- Step 5 (`cubic_step5_unique_3_2`): strict uniqueness at `(d, k) = (3, 2)`;
- `proof_thm_1_1_main`: full assembly across all `d ≥ 3` via Proposition 2.3, Lemma 2.1, Lemma 2.2,
  and the `(k - d)km`-dimensional moduli family.
-/

public section

namespace Apolar071

universe u

/-! ### Part 1: Lemmas 3.1--3.5 -/

/-- Lemma 3.1: Global surplus-overlap ceiling and private annihilators. -/
theorem proof_lem_3_1_budget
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
  lem_3_1_budget_impl hk hm hL D

/-- Lemma 3.2(3): Socle rank bounds for on-line and off-line local cubic components. -/
theorem proof_lem_3_2_socle_bounds
    {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {L : Fin k → Fin 2 → K} (hL : PairwiseNonProp L)
    (D : CubicDecomp K m L) (q : D.idx) (x : Fin 2 → K) :
    (OnLine (D.pt q) → (∃ x' : Fin 2 → K, hessianUMatrix (D.Fcomp q) x' ≠ 0) →
      2 ≤ schemeLen (D.comp q) ∧
      (hessianUMatrix (D.Fcomp q) x).rank ≤ schemeLen (D.comp q) - 2) ∧
    (¬ OnLine (D.pt q) →
      (hessianUMatrix (D.Fcomp q) x).rank ≤ schemeLen (D.comp q)) :=
  lem_3_2_socle_bounds_impl hk hm hL D q x

/-- Lemma 3.3: Private-annihilator off-line bound `d_q^U ≤ Δ(W_q) + 2Ω + 5`. -/
theorem proof_lem_3_3_offline
    {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {L : Fin k → Fin 2 → K} (hL : PairwiseNonProp L)
    (D : CubicDecomp K m L) (q : D.idx) (hoff : ¬ OnLine (D.pt q)) :
    compUDim (D.Fcomp q) ≤ compSurplus (D.comp q) (D.Fcomp q) + 2 * decompOmega D + 5 :=
  lem_3_3_offline_impl hk hm hL D q hoff

/-- Lemma 3.4: Curvilinear-safe `S_0`-collapse `dim(U_rem) ≤ 2Ω² + 5Ω`. -/
theorem proof_lem_3_4_s0
    {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {L : Fin k → Fin 2 → K} (hL : PairwiseNonProp L)
    (D : CubicDecomp K m L) :
    Module.finrank K ((Fin k × Fin m → K) ⧸ decompUbig D) ≤
      2 * decompOmega D ^ 2 + 5 * decompOmega D :=
  lem_3_4_s0_impl hk hm hL D

/-- Lemma 3.5: Unit-automorphism pigeonhole on-line bounds. -/
theorem proof_lem_3_5_online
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
  lem_3_5_online_impl hk hm hL D q hon

/-! ### Part 2: Linear Algebra Helpers -/

section MainTheoremHelpers

variable {K : Type u} [Field K]

lemma matrix_range_sum_le {α β : Type*} [Fintype β] [DecidableEq β]
    (s : Finset α) (M : α → Matrix β β K) :
    LinearMap.range (∑ a ∈ s, M a).mulVecLin ≤ ⨆ a ∈ s, LinearMap.range (M a).mulVecLin := by
  rintro _ ⟨v, rfl⟩
  have hsum : (∑ a ∈ s, M a).mulVecLin v = ∑ a ∈ s, (M a).mulVecLin v := by
    ext b
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply,
      Finset.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hsum]
  refine Submodule.sum_mem _ fun a ha => ?_
  exact Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem ha ⟨v, rfl⟩)

lemma matrix_rank_sum_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (M : α → Matrix β β K) :
    (∑ a : α, M a).rank ≤ ∑ a : α, (M a).rank := by
  have hle : LinearMap.range (∑ a : α, M a).mulVecLin ≤ ⨆ a : α, LinearMap.range (M a).mulVecLin := by
    simpa using matrix_range_sum_le Finset.univ M
  calc (∑ a : α, M a).rank
      = Module.finrank K (LinearMap.range (∑ a : α, M a).mulVecLin) := rfl
    _ ≤ Module.finrank K ↥(⨆ a : α, LinearMap.range (M a).mulVecLin) := Submodule.finrank_mono hle
    _ ≤ ∑ a : α, (M a).rank := finrank_iSup_le_sum (fun a => LinearMap.range (M a).mulVecLin)

lemma range_diagonal_mulVecLin {β : Type*} [Fintype β] [DecidableEq β] (d : β → K) :
    (LinearMap.range (Matrix.diagonal d).mulVecLin : Set (β → K)) =
      {v : β → K | ∀ b : β, d b = 0 → v b = 0} := by
  classical
  ext v
  simp only [SetLike.mem_coe, LinearMap.mem_range, Matrix.mulVecLin_apply, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, rfl⟩ b hb
    simp [Matrix.mulVec_diagonal, hb]
  · intro hv
    refine ⟨fun b => if d b = 0 then 0 else (d b)⁻¹ * v b, ?_⟩
    funext b
    rw [Matrix.mulVec_diagonal]
    by_cases hb : d b = 0
    · simp [hb, hv b hb]
    · simp [hb]

lemma finrank_diagonal_range {β : Type*} [Fintype β] [DecidableEq β] [DecidableEq K] (d : β → K) :
    (Matrix.diagonal d).rank = (Finset.univ.filter (fun b : β => d b ≠ 0)).card := by
  let S : Finset β := Finset.univ.filter (fun b => d b ≠ 0)
  let e : LinearMap.range (Matrix.diagonal d).mulVecLin ≃ₗ[K] (S → K) :=
    { toFun := fun v b => v.1 b.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun w =>
        ⟨fun b => if h : b ∈ S then w ⟨b, h⟩ else 0, by
          refine ⟨fun b => if h : b ∈ S then (d b)⁻¹ * w ⟨b, h⟩ else 0, ?_⟩
          funext b
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal]
          by_cases hb : b ∈ S
          · have hdb : d b ≠ 0 := (Finset.mem_filter.mp hb).2
            simp [hb, mul_inv_cancel_left₀ hdb]
          · simp [hb]⟩
      left_inv := fun ⟨v, hv⟩ => by
        apply Subtype.ext
        funext b
        obtain ⟨w, rfl⟩ := hv
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal]
        by_cases hb : b ∈ S
        · simp [hb]
        · have hdb : d b = 0 := by
            by_contra hne; exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hne⟩)
          simp [hb, hdb]
      right_inv := fun w => by
        ext ⟨b, hb⟩
        simp [hb] }
  change Module.finrank K (LinearMap.range (Matrix.diagonal d).mulVecLin) = S.card
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_coe]

lemma disjoint_of_iSup_eq_top_of_sum_finrank_eq
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {α : Type*} [Fintype α] [DecidableEq α]
    (W : α → Submodule K V) (htop : (⨆ a : α, W a) = ⊤)
    (hsum : ∑ a : α, Module.finrank K (W a) = Module.finrank K V) (a₀ : α) :
    Disjoint (W a₀) (⨆ a ∈ Finset.univ.erase a₀, W a) := by
  let Wother : Submodule K V := ⨆ a ∈ Finset.univ.erase a₀, W a
  have hsup_top : W a₀ ⊔ Wother = ⊤ := by
    rw [← htop]
    apply le_antisymm
    · exact sup_le (le_iSup W a₀) (iSup₂_le fun a _ => le_iSup W a)
    · refine iSup_le fun a => ?_
      by_cases ha : a = a₀
      · subst ha; exact le_sup_left
      · exact le_trans (le_iSup₂_of_le a (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩) le_rfl)
          le_sup_right
  have hWother_le : Module.finrank K Wother ≤ ∑ a ∈ Finset.univ.erase a₀, Module.finrank K (W a) := by
    have h1 : Wother = ⨆ a : {x // x ∈ Finset.univ.erase a₀}, W a.1 := by
      simp [Wother, iSup_subtype]
    rw [h1]
    have hle : Module.finrank K ↥(⨆ a : {x // x ∈ Finset.univ.erase a₀}, W a.1) ≤
        ∑ a : {x // x ∈ Finset.univ.erase a₀}, Module.finrank K (W a.1) := by
      convert finrank_iSup_le_sum (fun a : {x // x ∈ Finset.univ.erase a₀} => W a.1)
    rw [Finset.sum_coe_sort (Finset.univ.erase a₀) (fun a => Module.finrank K (W a))] at hle
    exact hle
  have hsplit := Finset.add_sum_erase Finset.univ (fun a => Module.finrank K (W a)) (Finset.mem_univ a₀)
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq (W a₀) Wother
  rw [hsup_top, finrank_top] at hadd
  have hinf0 : Module.finrank K ↥(W a₀ ⊓ Wother) = 0 := by omega
  exact disjoint_iff.mpr (Submodule.finrank_eq_zero.mp hinf0)

lemma isLocalSchemeAt_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {I : Ideal (MvPolynomial ι K)} {v : ι → K} {c : K} (hc : c ≠ 0)
    (hloc : IsLocalSchemeAt I (c • v)) : IsLocalSchemeAt I v := by
  refine ⟨hloc.1, fun w => ?_⟩
  rw [hloc.2 w]
  constructor
  · rintro ⟨c', hc', rfl⟩
    exact ⟨c' * c, mul_ne_zero hc' hc, by rw [mul_smul]⟩
  · rintro ⟨c', hc', rfl⟩
    exact ⟨c' * c⁻¹, mul_ne_zero hc' (inv_ne_zero hc), by rw [mul_smul, inv_smul_smul₀ hc]⟩

lemma range_hessianUMatrix_le_compUImage [CharZero K] {k m : ℕ}
    {F : MvPolynomial (VarIdx k m) K} (hF : F.IsHomogeneous 3) (x : Fin 2 → K) :
    LinearMap.range (hessianUMatrix F x).mulVecLin ≤ compUImage F := by
  rw [← orthSub_orthSub (compUImage F)]
  rintro _ ⟨η, rfl⟩
  rw [mem_orthSub]
  intro ξ hξ
  rw [dotProduct_comm]
  change dotProduct ξ ((hessianUMatrix F x).mulVec η) = 0
  rw [hessianUMatrix_mulVec_dotProduct]
  have hact : apolarAct (linU ξ) F = 0 :=
    (apolarAct_linU_eq_zero_iff_compUImage hF ξ).mpr (mem_orthSub.mp hξ)
  rw [show linP x * linU ξ * linU η = (linP x * linU η) * linU ξ by ring,
    apolarAct_mul, hact, apolarAct_zero_right, map_zero]

lemma rank_sum_block_diag {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (V : α → Submodule K (β → K)) (htop : (⨆ r : α, V r) = ⊤)
    (hsumV : ∑ r : α, Module.finrank K (V r) = Fintype.card β)
    (M : α → Matrix β β K) (hMsym : ∀ r, (M r).IsSymm)
    (hMrange : ∀ r, LinearMap.range (M r).mulVecLin ≤ V r) :
    LinearMap.range (∑ r : α, M r).mulVecLin = ⨆ r : α, LinearMap.range (M r).mulVecLin ∧
    (∑ r : α, M r).rank = ∑ r : α, (M r).rank := by
  have hker_orth : ∀ r : α, orthSub (V r) ≤ LinearMap.ker (M r).mulVecLin := by
    intro r ξ hξ
    rw [LinearMap.mem_ker]
    ext b
    have h1 : (M r).mulVecLin ξ b = dotProduct (Pi.single b 1) ((M r).mulVec ξ) := by
      simp [dotProduct, Pi.single_apply]
    have h2 : dotProduct (Pi.single b 1) ((M r).mulVec ξ) =
        dotProduct ξ ((M r).mulVec (Pi.single b 1)) := by
      rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, (hMsym r).eq]
    rw [h1, h2]
    exact mem_orthSub.mp hξ _ (hMrange r ⟨Pi.single b 1, rfl⟩)
  have hrange_eq : LinearMap.range (∑ r : α, M r).mulVecLin =
      ⨆ r : α, LinearMap.range (M r).mulVecLin := by
    apply le_antisymm
    · simpa using matrix_range_sum_le Finset.univ M
    · rw [iSup_le_iff]
      intro r₀
      rintro _ ⟨η, rfl⟩
      let Wother := ⨆ r ∈ Finset.univ.erase r₀, V r
      have hdisj := disjoint_of_iSup_eq_top_of_sum_finrank_eq V htop (by simpa [Module.finrank_pi] using hsumV) r₀
      have horth_top : orthSub Wother ⊔ orthSub (V r₀) = ⊤ := by
        apply eq_top_of_orthSub_eq_bot
        rw [Submodule.eq_bot_iff]
        intro u hu
        have hu1 : u ∈ Wother := by
          rw [← orthSub_orthSub Wother, mem_orthSub]
          intro ξ hξ; exact mem_orthSub.mp hu ξ (Submodule.mem_sup_left hξ)
        have hu2 : u ∈ V r₀ := by
          rw [← orthSub_orthSub (V r₀), mem_orthSub]
          intro ξ hξ; exact mem_orthSub.mp hu ξ (Submodule.mem_sup_right hξ)
        exact Submodule.disjoint_def.mp hdisj u hu2 hu1
      have hη_mem : η ∈ orthSub Wother ⊔ orthSub (V r₀) := horth_top ▸ Submodule.mem_top
      obtain ⟨η₁, hη₁, η₂, hη₂, hηeq⟩ := Submodule.mem_sup.mp hη_mem
      refine ⟨η₁, ?_⟩
      have hsum_apply : (∑ r : α, M r).mulVecLin η₁ = ∑ r : α, (M r).mulVecLin η₁ := by
        ext b
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply,
          Finset.sum_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [hsum_apply]
      rw [Finset.sum_eq_single r₀]
      · have hη₂_ker : (M r₀).mulVecLin η₂ = 0 := hker_orth r₀ hη₂
        rw [← hηeq, map_add, hη₂_ker, add_zero]
      · intro r _ hrr0
        have hη₁_r : η₁ ∈ orthSub (V r) := mem_orthSub.mpr fun u hu =>
          mem_orthSub.mp hη₁ u (Submodule.mem_iSup_of_mem r (Submodule.mem_iSup_of_mem
            (Finset.mem_erase.mpr ⟨hrr0, Finset.mem_univ r⟩) hu))
        exact hker_orth r hη₁_r
      · intro h; exact (h (Finset.mem_univ r₀)).elim
  refine ⟨hrange_eq, ?_⟩
  have hfin_eq : ∀ s : Finset α,
      Module.finrank K ↥(⨆ r ∈ s, LinearMap.range (M r).mulVecLin) =
        ∑ r ∈ s, (M r).rank := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert r₀ s hr₀ ih =>
      rw [Finset.sum_insert hr₀]
      have hsup : (⨆ r ∈ insert r₀ s, LinearMap.range (M r).mulVecLin) =
          LinearMap.range (M r₀).mulVecLin ⊔ ⨆ r ∈ s, LinearMap.range (M r).mulVecLin := by
        simp [iSup_or, iSup_sup_eq]
      rw [hsup]
      have hdisjV := disjoint_of_iSup_eq_top_of_sum_finrank_eq V htop
        (by simpa [Module.finrank_pi] using hsumV) r₀
      have hle_other : (⨆ r ∈ s, LinearMap.range (M r).mulVecLin) ≤ ⨆ r ∈ Finset.univ.erase r₀, V r := by
        refine iSup₂_le fun r hr => ?_
        have hne : r ≠ r₀ := fun h => hr₀ (h ▸ hr)
        exact le_trans (hMrange r)
          (le_iSup₂_of_le r (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ r⟩) le_rfl)
      have hdisjM : Disjoint (LinearMap.range (M r₀).mulVecLin)
          (⨆ r ∈ s, LinearMap.range (M r).mulVecLin) :=
        hdisjV.mono (hMrange r₀) hle_other
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (M r₀).mulVecLin)
        (⨆ r ∈ s, LinearMap.range (M r).mulVecLin)
      rw [disjoint_iff.mp hdisjM, finrank_bot, add_zero, ih] at hadd
      exact hadd
  change Module.finrank K (LinearMap.range (∑ r : α, M r).mulVecLin) = ∑ r : α, (M r).rank
  rw [hrange_eq]
  have htop_univ : (⨆ r ∈ (Finset.univ : Finset α), LinearMap.range (M r).mulVecLin) =
      ⨆ r : α, LinearMap.range (M r).mulVecLin := by simp
  rw [← htop_univ]
  exact hfin_eq Finset.univ

/-! ### Part 3: Step 1 (Support Forcing) -/

lemma cubic_step1_support_forcing [CharZero K] [IsAlgClosed K]
    {k m : ℕ} (hk : 2 ≤ k) (hm : k ^ 3 + 11 * k ^ 2 + 12 * k < m)
    {L : Fin k → Fin 2 → K} (hL : PairwiseNonProp L)
    (D : CubicDecomp K m L) {x_gen : Fin 2 → K}
    (hx_gen : ∀ r : Fin k, x_gen 0 * L r 0 + x_gen 1 * L r 1 ≠ 0) :
    ∃ (q_of : Fin k → D.idx) (c_of : Fin k → K),
      Function.Injective q_of ∧
      (∀ s : Fin k, c_of s ≠ 0 ∧ D.pt (q_of s) = c_of s • pointVec (L s)) ∧
      (∀ s : Fin k, hessianUMatrix (D.Fcomp (q_of s)) x_gen ≠ 0) := by
  classical
  have hm1 : 1 ≤ m := by
    have : 0 < k ^ 3 + 11 * k ^ 2 + 12 * k := by positivity
    omega
  have hbud := lem_3_1_budget_impl hk hm1 hL D
  have hs0 := lem_3_4_s0_impl hk hm1 hL D
  let Sbig : Finset D.idx := Finset.univ.filter (fun q => 1 ≤ compSurplus (D.comp q) (D.Fcomp q))
  let isTarget : D.idx → Prop := fun q => ∃ s : Fin k, ∃ c : K, c ≠ 0 ∧ D.pt q = c • pointVec (L s)
  have hbound_Sbig : ∀ q : D.idx,
      (isTarget q → compUDim (D.Fcomp q) ≤ m + k * compSurplus (D.comp q) (D.Fcomp q) + (k + 1) * decompOmega D + 5) ∧
      (¬ isTarget q → compUDim (D.Fcomp q) ≤ k * compSurplus (D.comp q) (D.Fcomp q) + (k + 1) * decompOmega D + 5) := by
    intro q
    constructor
    · rintro ⟨s, c, hc, hpts⟩
      have hon : OnLine (D.pt q) := fun p => by rw [hpts]; simp [pointVec]
      have h5 := (lem_3_5_online_impl hk hm1 hL D q hon).2 ⟨s, c, hc, hpts⟩
      have h1 : (k - 1) * compSurplus (D.comp q) (D.Fcomp q) ≤ k * compSurplus (D.comp q) (D.Fcomp q) :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : k * decompOmega D ≤ (k + 1) * decompOmega D :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · intro hnot
      by_cases hon : OnLine (D.pt q)
      · have hextra : ∀ s : Fin k, ∀ c : K, D.pt q ≠ c • pointVec (L s) := by
          intro s c hc
          by_cases hc0 : c = 0
          · subst hc0; exact D.pt_nonprop.1 q (by simpa using hc)
          · exact hnot ⟨s, c, hc0, hc⟩
        have h5 := (lem_3_5_online_impl hk hm1 hL D q hon).1 hextra
        omega
      · have h3 := lem_3_3_offline_impl hk hm1 hL D q hon
        have h1 : compSurplus (D.comp q) (D.Fcomp q) ≤ k * compSurplus (D.comp q) (D.Fcomp q) :=
          Nat.le_mul_of_pos_left _ (by omega)
        have h2 : 2 * decompOmega D ≤ (k + 1) * decompOmega D :=
          Nat.mul_le_mul_right _ (by omega)
        omega
  have hsum_ceiling : ∀ T : Finset D.idx, T ⊆ Sbig →
      ∑ q ∈ T, compUDim (D.Fcomp q) + Module.finrank K ((Fin k × Fin m → K) ⧸ decompUbig D) ≤
        (T.filter isTarget).card * m + (k ^ 3 + 11 * k ^ 2 + 10 * k) := by
    intro T hTsub
    have hSbig_card_le : Sbig.card ≤ decompDbig D := by
      calc Sbig.card = ∑ _q ∈ Sbig, 1 := by simp
        _ ≤ ∑ q ∈ Sbig, compSurplus (D.comp q) (D.Fcomp q) :=
            Finset.sum_le_sum fun q hq => (Finset.mem_filter.mp hq).2
        _ ≤ ∑ q : D.idx, compSurplus (D.comp q) (D.Fcomp q) :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ Sbig)
    have hT_card_le : T.card ≤ decompDbig D := le_trans (Finset.card_le_card hTsub) hSbig_card_le
    have hT_surp_le : ∑ q ∈ T, compSurplus (D.comp q) (D.Fcomp q) ≤ decompDbig D :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ T)
    have hsum_T : ∑ q ∈ T, compUDim (D.Fcomp q) ≤
        (T.filter isTarget).card * m +
          k * (∑ q ∈ T, compSurplus (D.comp q) (D.Fcomp q)) +
          T.card * ((k + 1) * decompOmega D + 5) := by
      have hstep : ∑ q ∈ T, compUDim (D.Fcomp q) ≤
          ∑ q ∈ T, ((if isTarget q then m else 0) +
            (k * compSurplus (D.comp q) (D.Fcomp q) + ((k + 1) * decompOmega D + 5))) := by
        refine Finset.sum_le_sum fun q _ => ?_
        split_ifs with hq
        · have := (hbound_Sbig q).1 hq; omega
        · have := (hbound_Sbig q).2 hq; omega
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
        Finset.sum_const, smul_eq_mul] at hstep
      have hfilt : (Finset.filter isTarget T).card = (T.filter isTarget).card := rfl
      rw [hfilt] at hstep
      omega
    have hDO : decompDbig D + decompOmega D ≤ 2 * k := hbud.2.2.2.2.1
    have hD_le : decompDbig D ≤ 2 * k := by omega
    have hO_le : decompOmega D ≤ 2 * k := by omega
    have hamgm : decompDbig D * decompOmega D ≤ k ^ 2 := by
      have hsq : 4 * (decompDbig D * decompOmega D) ≤ (decompDbig D + decompOmega D) ^ 2 := by
        zify
        nlinarith [sq_nonneg ((decompDbig D : ℤ) - (decompOmega D : ℤ))]
      have hsq2 : (decompDbig D + decompOmega D) ^ 2 ≤ (2 * k) ^ 2 := Nat.pow_le_pow_left hDO 2
      have h4 : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
      omega
    have hOsq : decompOmega D ^ 2 ≤ 4 * k ^ 2 := by
      have := Nat.pow_le_pow_left hO_le 2
      have h4 : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
      omega
    have hterm1 : k * (∑ q ∈ T, compSurplus (D.comp q) (D.Fcomp q)) ≤ 2 * k ^ 2 := by
      calc k * (∑ q ∈ T, compSurplus (D.comp q) (D.Fcomp q))
          ≤ k * decompDbig D := Nat.mul_le_mul_left k hT_surp_le
        _ ≤ k * (2 * k) := Nat.mul_le_mul_left k hD_le
        _ = 2 * k ^ 2 := by ring
    have hterm2 : T.card * ((k + 1) * decompOmega D + 5) ≤ (k + 1) * k ^ 2 + 5 * decompDbig D := by
      calc T.card * ((k + 1) * decompOmega D + 5)
          ≤ decompDbig D * ((k + 1) * decompOmega D + 5) := Nat.mul_le_mul_right _ hT_card_le
        _ = (k + 1) * (decompDbig D * decompOmega D) + 5 * decompDbig D := by ring
        _ ≤ (k + 1) * k ^ 2 + 5 * decompDbig D :=
            Nat.add_le_add_right (Nat.mul_le_mul_left (k + 1) hamgm) _
    have hpoly : 2 * k ^ 2 + ((k + 1) * k ^ 2 + 5 * decompDbig D) + (2 * (4 * k ^ 2) + 5 * decompOmega D) ≤
        k ^ 3 + 11 * k ^ 2 + 10 * k := by
      have h1 : 5 * decompDbig D + 5 * decompOmega D = 5 * (decompDbig D + decompOmega D) := by ring
      have h2 : 5 * (decompDbig D + decompOmega D) ≤ 10 * k := by omega
      have h3 : 2 * k ^ 2 + (k + 1) * k ^ 2 + 2 * (4 * k ^ 2) = k ^ 3 + 11 * k ^ 2 := by ring
      omega
    omega
  have hkm_le_Sbig : k * m ≤
      ∑ q ∈ Sbig, compUDim (D.Fcomp q) + Module.finrank K ((Fin k × Fin m → K) ⧸ decompUbig D) := by
    have hq := Submodule.finrank_quotient_add_finrank (decompUbig D)
    have hUbig_le : Module.finrank K (decompUbig D) ≤ ∑ q ∈ Sbig, compUDim (D.Fcomp q) := by
      have hUbig_eq : decompUbig D = ⨆ q : {x // x ∈ Sbig}, compUImage (D.Fcomp q.1) := by
        simp [decompUbig, Sbig, iSup_subtype]
      rw [hUbig_eq]
      have h1 : Module.finrank K ↥(⨆ q : {x // x ∈ Sbig}, compUImage (D.Fcomp q.1)) ≤
          ∑ q : {x // x ∈ Sbig}, compUDim (D.Fcomp q.1) :=
        finrank_iSup_le_sum (fun q : {x // x ∈ Sbig} => compUImage (D.Fcomp q.1))
      rwa [Finset.sum_coe_sort Sbig (fun q => compUDim (D.Fcomp q))] at h1
    rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hq
    omega
  have hall_targets : ∀ s : Fin k, ∃ q : D.idx, ∃ c : K, c ≠ 0 ∧ D.pt q = c • pointVec (L s) := by
    intro s₀
    by_contra hmiss
    have hex_s : ∀ q ∈ Sbig.filter isTarget, ∃ s : Fin k, s ≠ s₀ ∧ ∃ c : K, c ≠ 0 ∧ D.pt q = c • pointVec (L s) := by
      intro q hq
      obtain ⟨s, c, hc, hpts⟩ := (Finset.mem_filter.mp hq).2
      refine ⟨s, fun hs => hmiss ⟨q, c, hc, hs ▸ hpts⟩, c, hc, hpts⟩
    let targetOf : D.idx → Fin k := fun q =>
      if h : q ∈ Sbig.filter isTarget then Classical.choose (hex_s q h) else s₀
    have hcard_le : (Sbig.filter isTarget).card ≤ k - 1 := by
      have hinj : Set.InjOn targetOf (Sbig.filter isTarget) := by
        intro q1 hq1 q2 hq2 heq
        have h1 := Classical.choose_spec (hex_s q1 hq1)
        have h2 := Classical.choose_spec (hex_s q2 hq2)
        have ht1 : targetOf q1 = Classical.choose (hex_s q1 hq1) := by
          change (if h : q1 ∈ Sbig.filter isTarget then Classical.choose (hex_s q1 h) else s₀) = _
          split_ifs with h
          · rfl
          · exact absurd hq1 h
        have ht2 : targetOf q2 = Classical.choose (hex_s q2 hq2) := by
          change (if h : q2 ∈ Sbig.filter isTarget then Classical.choose (hex_s q2 h) else s₀) = _
          split_ifs with h
          · rfl
          · exact absurd hq2 h
        rw [ht1, ht2] at heq
        obtain ⟨_, c1, hc1, hp1⟩ := h1
        obtain ⟨_, c2, hc2, hp2⟩ := h2
        by_contra hne
        apply D.pt_nonprop.2 q1 q2 hne (c1 * c2⁻¹)
        rw [hp1, hp2, heq, mul_smul, inv_smul_smul₀ hc2]
      have hsub : (Sbig.filter isTarget).image targetOf ⊆ Finset.univ.erase s₀ := by
        intro s hs
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hs
        rw [Finset.mem_erase]
        have ht : targetOf q = Classical.choose (hex_s q hq) := by
          change (if h : q ∈ Sbig.filter isTarget then Classical.choose (hex_s q h) else s₀) = _
          simp [hq]
        rw [ht]
        exact ⟨(Classical.choose_spec (hex_s q hq)).1, Finset.mem_univ _⟩
      calc (Sbig.filter isTarget).card
          = ((Sbig.filter isTarget).image targetOf).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ.erase s₀).card := Finset.card_le_card hsub
        _ = k - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ s₀), Finset.card_univ, Fintype.card_fin]
    have hceil := hsum_ceiling Sbig Finset.Subset.rfl
    have hmul : (Sbig.filter isTarget).card * m ≤ (k - 1) * m := Nat.mul_le_mul_right m hcard_le
    have hkm_split : k * m = m + (k - 1) * m := by
      have : k = 1 + (k - 1) := by omega
      calc k * m = (1 + (k - 1)) * m := congrArg (· * m) this
        _ = m + (k - 1) * m := by rw [Nat.add_mul, one_mul]
    omega
  choose q_of c_of hc_of hpt_of using hall_targets
  have hq_of_inj : Function.Injective q_of := by
    intro s1 s2 heq
    by_contra hne
    have h1 : c_of s1 • pointVec (k := k) (m := m) (L s1) = c_of s2 • pointVec (L s2) :=
      (hpt_of s1).symm.trans (heq ▸ hpt_of s2)
    apply hL.2 s1 s2 hne ((c_of s1)⁻¹ * c_of s2)
    funext a
    have ha := congrFun h1 (Sum.inl a)
    simp only [pointVec, Sum.elim_inl, Pi.smul_apply, smul_eq_mul] at ha ⊢
    rw [mul_assoc, ← ha, inv_mul_cancel_left₀ (hc_of s1)]
  have hq_of_onLine : ∀ s : Fin k, OnLine (D.pt (q_of s)) := fun s p => by
    rw [hpt_of s]; simp [pointVec]
  have hq_of_Sbig : ∀ s : Fin k, q_of s ∈ Sbig := fun s =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbud.2.1 (q_of s) (hq_of_onLine s)⟩
  have hq_of_hess_ne : ∀ s : Fin k, hessianUMatrix (D.Fcomp (q_of s)) x_gen ≠ 0 := by
    intro s
    have hcard_erase : ((Sbig.erase (q_of s)).filter isTarget).card ≤ k - 1 := by
      have hsub : ((Sbig.erase (q_of s)).filter isTarget) ⊆ (Finset.univ.erase s).image q_of := by
        intro q hq
        have hq_ne : q ≠ q_of s := Finset.ne_of_mem_erase (Finset.mem_filter.mp hq).1
        obtain ⟨r, c, hc, hptr⟩ := (Finset.mem_filter.mp hq).2
        have hqr : q = q_of r := by
          by_contra hne
          apply D.pt_nonprop.2 q (q_of r) hne (c * (c_of r)⁻¹)
          rw [hptr, hpt_of r, mul_smul, inv_smul_smul₀ (hc_of r)]
        have hrs : r ≠ s := fun h => hq_ne (h ▸ hqr)
        exact Finset.mem_image.mpr ⟨r, Finset.mem_erase.mpr ⟨hrs, Finset.mem_univ r⟩, hqr.symm⟩
      calc ((Sbig.erase (q_of s)).filter isTarget).card
          ≤ ((Finset.univ.erase s).image q_of).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ.erase s).card := Finset.card_image_le
        _ = k - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin]
    have hceil := hsum_ceiling (Sbig.erase (q_of s)) (Finset.erase_subset _ _)
    have hsplit := Finset.add_sum_erase Sbig (fun q => compUDim (D.Fcomp q)) (hq_of_Sbig s)
    have hmul : ((Sbig.erase (q_of s)).filter isTarget).card * m ≤ (k - 1) * m :=
      Nat.mul_le_mul_right m hcard_erase
    have hkm_split : k * m = m + (k - 1) * m := by
      have : k = 1 + (k - 1) := by omega
      calc k * m = (1 + (k - 1)) * m := congrArg (· * m) this
        _ = m + (k - 1) * m := by rw [Nat.add_mul, one_mul]
    have hO_le : decompOmega D ≤ 2 * k := by have := hbud.2.2.2.2.1; omega
    have hpriv_pos : 1 ≤ Module.finrank K (privateAnn D (q_of s)) := by
      have := (hbud.2.2.2.2.2 (q_of s)).1
      omega
    have hpriv_ne : privateAnn D (q_of s) ≠ ⊥ := fun hbot => by
      rw [hbot, finrank_bot] at hpriv_pos; omega
    obtain ⟨ξ, hξ_mem, hξ_ne⟩ : ∃ ξ ∈ privateAnn D (q_of s), ξ ≠ 0 := by
      by_contra hno
      apply hpriv_ne
      rw [Submodule.eq_bot_iff]
      intro ξ hξ; by_contra hne; exact hno ⟨ξ, hξ, hne⟩
    have hex_p : ∃ p : Fin k × Fin m, ξ p ≠ 0 := by
      by_contra hno; apply hξ_ne; funext p; by_contra hp; exact hno ⟨p, hp⟩
    obtain ⟨p, hp⟩ := hex_p
    intro hM0
    have hdot := hessianUMatrix_mulVec_dotProduct (D.Fcomp (q_of s)) x_gen (Pi.single p 1) ξ
    rw [hM0, Matrix.zero_mulVec, dotProduct_zero] at hdot
    have hact_eq : apolarAct (linP x_gen * linU (Pi.single p 1) * linU ξ) (D.Fcomp (q_of s)) =
        apolarAct (linP x_gen * linU (Pi.single p 1) * linU ξ) (formF (m := m) 3 L) := by
      rw [apolarAct_mul, (hbud.2.2.2.2.2 (q_of s)).2 ξ hξ_mem, ← apolarAct_mul]
    rw [hact_eq, constantCoeff_apolarAct_linP_linU_linU_formF3] at hdot
    rw [Finset.sum_eq_single p (fun p' _ hp' => by simp [Pi.single_eq_of_ne hp'])
      (fun h => (h (Finset.mem_univ p)).elim)] at hdot
    simp only [Pi.single_eq_same, one_mul] at hdot
    exact mul_ne_zero (mul_ne_zero two_ne_zero (hx_gen p.1)) hp hdot.symm
  exact ⟨q_of, c_of, hq_of_inj, fun s => ⟨hc_of s, hpt_of s⟩, hq_of_hess_ne⟩

/-! ### Part 4: Target Local Socle Invariance Lemma (used by Steps 3 and 4) -/

lemma cubic_target_socle_props [CharZero K] [IsAlgClosed K]
    {k m : ℕ} {L : Fin k → Fin 2 → K} (D : CubicDecomp K m L)
    (q : D.idx) (s : Fin k) {c : K} (hc : c ≠ 0) (hpts : D.pt q = c • pointVec (L s))
    {x_gen : Fin 2 → K} (hxs : x_gen 0 * L s 0 + x_gen 1 * L s 1 ≠ 0)
    (hlen2 : 2 ≤ schemeLen (D.comp q))
    (hrank_eq : (hessianUMatrix (D.Fcomp q) x_gen).rank = schemeLen (D.comp q) - 2) :
    let Vq := LinearMap.range (hessianUMatrix (D.Fcomp q) x_gen).mulVecLin
    (∀ ξ ∈ orthSub Vq, ∀ η₁ η₂ : Fin k × Fin m → K,
      apolarAct (linU ξ * linU η₁ * linU η₂) (D.Fcomp q) = 0) ∧
    (∀ x' : Fin 2 → K, LinearMap.range (hessianUMatrix (D.Fcomp q) x').mulVecLin ≤ Vq) ∧
    (∀ x' : Fin 2 → K, x' 0 * L s 0 + x' 1 * L s 1 ≠ 0 →
      (hessianUMatrix (D.Fcomp q) x').rank = Module.finrank K Vq) := by
  intro Vq
  have hloc_s : IsLocalSchemeAt (D.comp q) (pointVec (L s)) :=
    isLocalSchemeAt_smul hc (hpts ▸ D.comp_local q)
  have hF3 : (D.Fcomp q).IsHomogeneous 3 :=
    (MvPolynomial.mem_homogeneousSubmodule 3 _).mp (D.Fcomp_homog q)
  let c_x : K := x_gen 0 * L s 0 + x_gen 1 * L s 1
  let y0P : Fin 2 → K := c_x⁻¹ • x_gen
  let y₀ : MvPolynomial (VarIdx k m) K := linP y0P
  have hy₀_hom : y₀.IsHomogeneous 1 := linP_isHomogeneous y0P
  have hy₀_ev : MvPolynomial.eval (pointVec (L s)) y₀ = 1 := by
    rw [eval_linP]
    simp only [pointVec, Sum.elim_inl, y0P, Pi.smul_apply, smul_eq_mul]
    have : c_x⁻¹ * x_gen 0 * L s 0 + c_x⁻¹ * x_gen 1 * L s 1 = c_x⁻¹ * c_x := by
      dsimp only [c_x]; ring
    rw [this, inv_mul_cancel₀ hxs]
  have hnzd := localScheme_nzd hloc_s hy₀_hom hy₀_ev
  obtain ⟨hlocA, hfinA, hmA_iff, hmA_fin, hnilp⟩ := localScheme_isLocalRing hloc_s hy₀_hom hy₀_ev
  let J := D.comp q ⊔ Ideal.span ({y₀ - 1} : Set (MvPolynomial (VarIdx k m) K))
  let A := MvPolynomial (VarIdx k m) K ⧸ J
  let _ := hlocA
  have _ : FiniteDimensional K A :=
    Module.finite_of_finrank_pos (hfinA.symm ▸ (schemeLen_pos hloc_s.1).1)
  let mA : Submodule K A := (IsLocalRing.maximalIdeal A).restrictScalars K
  have hmA_fin' : Module.finrank K mA + 1 = schemeLen (D.comp q) := hmA_fin
  have hmA_ne : IsLocalRing.maximalIdeal A ≠ ⊥ := by
    intro hbot
    have h0 : Module.finrank K mA = 0 := by
      change Module.finrank K ((IsLocalRing.maximalIdeal A).restrictScalars K) = 0
      rw [hbot]; exact finrank_bot K A
    omega
  obtain ⟨s_soc, hs_mA, hs_ne, hs_mul⟩ := exists_nonzero_socle_of_isLocalRing hnilp hmA_ne
  obtain ⟨Λ, hΛ⟩ := exists_local_duality_functional hloc_s.1 hy₀_hom hnzd hF3 (D.Fcomp_apolar q)
  have hy0_one : Ideal.Quotient.mk J y₀ = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk J), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
  let B0 : mA →ₗ[K] (mA →ₗ[K] K) :=
    { toFun := fun a =>
        { toFun := fun b => Λ (a.1 * b.1)
          map_add' := fun _ _ => by simp [mul_add]
          map_smul' := fun c b => by
            change Λ (a.1 * (c • b.1)) = c * Λ (a.1 * b.1)
            rw [mul_smul_comm, map_smul, smul_eq_mul] }
      map_add' := fun _ _ => by ext b; simp [add_mul]
      map_smul' := fun c a => by
        ext b
        change Λ ((c • a.1) * b.1) = c * Λ (a.1 * b.1)
        rw [smul_mul_assoc, map_smul, smul_eq_mul] }
  let T : (Fin k × Fin m → K) →ₗ[K] mA :=
    { toFun := fun ξ => ⟨Ideal.Quotient.mk J (linU ξ), (hmA_iff _).mpr (by simp [eval_linU, pointVec])⟩
      map_add' := fun ξ1 ξ2 => by
        apply Subtype.ext
        change Ideal.Quotient.mk J (linU (ξ1 + ξ2)) =
          Ideal.Quotient.mk J (linU ξ1) + Ideal.Quotient.mk J (linU ξ2)
        rw [linU_add, map_add]
      map_smul' := fun c ξ => by
        apply Subtype.ext
        change Ideal.Quotient.mk J (linU (c • ξ)) = c • Ideal.Quotient.mk J (linU ξ)
        rw [linU_smul, ← MvPolynomial.smul_eq_C_mul]
        exact map_smul (Ideal.Quotient.mkₐ K J) c _ }
  have hB0_T : ∀ ξ η : Fin k × Fin m → K,
      dotProduct ξ ((hessianUMatrix (D.Fcomp q) x_gen).mulVec η) = c_x * B0 (T ξ) (T η) := by
    intro ξ η
    rw [hessianUMatrix_mulVec_dotProduct]
    have hlinx : linP (k := k) (m := m) x_gen = MvPolynomial.C c_x * y₀ := by
      dsimp only [y₀, y0P, linP]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel_left₀ hxs,
        ← mul_assoc, ← map_mul, mul_inv_cancel_left₀ hxs]
    rw [hlinx, mul_assoc, mul_assoc, ← MvPolynomial.smul_eq_C_mul, apolarAct_smul_left,
      MvPolynomial.constantCoeff_smul, smul_eq_mul]
    congr 1
    have h2 : (linU ξ * linU η).IsHomogeneous 2 := (linU_isHomogeneous ξ).mul (linU_isHomogeneous η)
    have hΛ2 := hΛ 2 (by norm_num) _ h2
    simp only [Nat.reduceSub, pow_one] at hΛ2
    rw [← hΛ2]
    change Λ (Ideal.Quotient.mk J (linU ξ * linU η)) = Λ (Ideal.Quotient.mk J (linU ξ) * Ideal.Quotient.mk J (linU η))
    rw [map_mul]
  let socM : Submodule K mA :=
    { carrier := {a : mA | ∀ b ∈ IsLocalRing.maximalIdeal A, a.1 * b = 0}
      add_mem' := fun {a1 a2} h1 h2 b hb => by
        change (a1.1 + a2.1) * b = 0; rw [add_mul, h1 b hb, h2 b hb, add_zero]
      zero_mem' := fun b _ => by change (0 : A) * b = 0; simp
      smul_mem' := fun c {a} h b hb => by
        change (c • a.1) * b = 0; rw [smul_mul_assoc, h b hb, smul_zero] }
  have hsoc_le_ker : socM ≤ LinearMap.ker B0 := by
    intro a ha
    rw [LinearMap.mem_ker]
    ext b
    change Λ (a.1 * b.1) = 0
    rw [ha b.1 b.2, map_zero]
  have hsoc_pos : 1 ≤ Module.finrank K socM := by
    have hmem : (⟨s_soc, hs_mA⟩ : mA) ∈ socM := hs_mul
    have hne : (⟨s_soc, hs_mA⟩ : mA) ≠ 0 := fun h => hs_ne (congrArg Subtype.val h)
    have hbot : socM ≠ ⊥ := fun hb => hne (by rw [hb] at hmem; exact hmem)
    exact Nat.pos_of_ne_zero (fun h0 => hbot (Submodule.finrank_eq_zero.mp h0))
  have hrank_le_B0T : Module.finrank K Vq ≤ Module.finrank K (LinearMap.range (B0.comp T)) := by
    let evalDot : (mA →ₗ[K] K) →ₗ[K] (Fin k × Fin m → K) :=
      { toFun := fun φ p => c_x * φ (T (Pi.single p 1))
        map_add' := fun _ _ => by ext p; simp [mul_add]
        map_smul' := fun c φ => by ext p; simp; ring }
    have hcomp : (hessianUMatrix (D.Fcomp q) x_gen).mulVecLin = evalDot.comp (B0.comp T) := by
      apply LinearMap.ext; intro η; funext p
      have h1 : (hessianUMatrix (D.Fcomp q) x_gen).mulVecLin η p =
          dotProduct (Pi.single p 1) ((hessianUMatrix (D.Fcomp q) x_gen).mulVec η) := by
        simp [dotProduct, Pi.single_apply]
      rw [h1, hB0_T]
      change c_x * Λ ((T (Pi.single p 1)).1 * (T η).1) = c_x * Λ ((T η).1 * (T (Pi.single p 1)).1)
      rw [mul_comm (T (Pi.single p 1)).1]
    change Module.finrank K (LinearMap.range (hessianUMatrix (D.Fcomp q) x_gen).mulVecLin) ≤ _
    rw [hcomp, LinearMap.range_comp]
    exact Submodule.finrank_map_le evalDot (LinearMap.range (B0.comp T))
  have hrank_Vq : Module.finrank K Vq = schemeLen (D.comp q) - 2 := hrank_eq
  have hrn_B0 := LinearMap.finrank_range_add_finrank_ker B0
  have hle_range : Module.finrank K (LinearMap.range (B0.comp T)) ≤ Module.finrank K (LinearMap.range B0) :=
    Submodule.finrank_mono (LinearMap.range_comp_le_range T B0)
  have hle_soc : Module.finrank K socM ≤ Module.finrank K (LinearMap.ker B0) :=
    Submodule.finrank_mono hsoc_le_ker
  have hker_eq_soc : LinearMap.ker B0 = socM := by
    symm; exact Submodule.eq_of_le_of_finrank_eq hsoc_le_ker (by omega)
  have hrangeT_sup_soc : LinearMap.range T ⊔ socM = ⊤ := by
    have hB0T_eq : LinearMap.range (B0.comp T) = LinearMap.range B0 :=
      Submodule.eq_of_le_of_finrank_eq (LinearMap.range_comp_le_range T B0) (by omega)
    rw [eq_top_iff]
    intro a _
    have hmem : B0 a ∈ LinearMap.range (B0.comp T) := hB0T_eq.symm ▸ ⟨a, rfl⟩
    obtain ⟨ξ, hξ⟩ := hmem
    have hker : a - T ξ ∈ LinearMap.ker B0 := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact hξ.symm
    rw [hker_eq_soc] at hker
    have : a = T ξ + (a - T ξ) := by abel
    rw [this]
    exact Submodule.add_mem_sup ⟨ξ, rfl⟩ hker
  have horth_soc : ∀ ξ ∈ orthSub Vq, T ξ ∈ socM := by
    intro ξ hξ
    rw [← hker_eq_soc, LinearMap.mem_ker]
    ext b
    have hb_mem : b ∈ LinearMap.range T ⊔ socM := hrangeT_sup_soc ▸ Submodule.mem_top
    obtain ⟨_, ⟨η, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.mp hb_mem
    change Λ ((T ξ).1 * ((T η).1 + z.1)) = 0
    rw [mul_add, map_add]
    have hz0 : (T ξ).1 * z.1 = 0 := by rw [mul_comm]; exact hz (T ξ).1 (T ξ).2
    have hη0 : B0 (T ξ) (T η) = 0 := by
      have h1 := hB0_T ξ η
      have h2 : dotProduct ξ ((hessianUMatrix (D.Fcomp q) x_gen).mulVec η) = 0 :=
        mem_orthSub.mp hξ _ ⟨η, rfl⟩
      rw [h2] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left hxs
    rw [hz0, map_zero, add_zero]
    exact hη0
  have hconseq1 : ∀ ξ ∈ orthSub Vq, ∀ η₁ η₂ : Fin k × Fin m → K,
      apolarAct (linU ξ * linU η₁ * linU η₂) (D.Fcomp q) = 0 := by
    intro ξ hξ η₁ η₂
    have h3 : (linU ξ * linU η₁ * linU η₂).IsHomogeneous 3 :=
      ((linU_isHomogeneous ξ).mul (linU_isHomogeneous η₁)).mul (linU_isHomogeneous η₂)
    rw [apolarAct_eq_C_constantCoeff h3 hF3]
    have hΛ3 := hΛ 3 le_rfl _ h3
    simp only [Nat.sub_self, pow_zero, one_mul] at hΛ3
    rw [← hΛ3, map_mul (Ideal.Quotient.mk J), map_mul (Ideal.Quotient.mk J)]
    have hmul0 : (T ξ).1 * (T η₁).1 = 0 := horth_soc ξ hξ (T η₁).1 (T η₁).2
    change MvPolynomial.C (Λ ((T ξ).1 * (T η₁).1 * (T η₂).1)) = 0
    rw [hmul0, zero_mul, map_zero, map_zero]
  have hconseq2 : ∀ x' : Fin 2 → K,
      LinearMap.range (hessianUMatrix (D.Fcomp q) x').mulVecLin ≤ Vq := by
    intro x'
    rw [← orthSub_orthSub Vq]
    rintro _ ⟨η, rfl⟩
    rw [mem_orthSub]
    intro ξ hξ
    rw [dotProduct_comm]
    change dotProduct ξ ((hessianUMatrix (D.Fcomp q) x').mulVec η) = 0
    rw [hessianUMatrix_mulVec_dotProduct]
    have h3 : (linP x' * linU ξ * linU η).IsHomogeneous 3 :=
      ((linP_isHomogeneous (K := K) (k := k) (m := m) x').mul (linU_isHomogeneous ξ)).mul
        (linU_isHomogeneous η)
    have hΛ3 := hΛ 3 le_rfl _ h3
    simp only [Nat.sub_self, pow_zero, one_mul] at hΛ3
    rw [← hΛ3, map_mul (Ideal.Quotient.mk J), map_mul (Ideal.Quotient.mk J), mul_assoc]
    have hmul0 : (T ξ).1 * (T η).1 = 0 := horth_soc ξ hξ (T η).1 (T η).2
    change Λ (Ideal.Quotient.mk J (linP x') * ((T ξ).1 * (T η).1)) = 0
    rw [hmul0, mul_zero, map_zero]
  have hconseq3 : ∀ x' : Fin 2 → K, x' 0 * L s 0 + x' 1 * L s 1 ≠ 0 →
      (hessianUMatrix (D.Fcomp q) x').rank = Module.finrank K Vq := by
    intro x' hx'ne
    let cx' : K := x' 0 * L s 0 + x' 1 * L s 1
    have hle_r : (hessianUMatrix (D.Fcomp q) x').rank ≤ Module.finrank K Vq :=
      Submodule.finrank_mono (hconseq2 x')
    let y'_poly : MvPolynomial (VarIdx k m) K := MvPolynomial.C cx'⁻¹ * linP x' - y₀
    have hy'_mA : Ideal.Quotient.mk J y'_poly ∈ IsLocalRing.maximalIdeal A :=
      (hmA_iff y'_poly).mpr (by
        dsimp only [y'_poly]
        rw [map_sub, map_mul, MvPolynomial.eval_C, hy₀_ev, eval_linP]
        simp only [pointVec, Sum.elim_inl]
        have : cx'⁻¹ * (x' 0 * L s 0 + x' 1 * L s 1) = 1 := inv_mul_cancel₀ hx'ne
        rw [this, sub_self])
    have hlinx'_mk : Ideal.Quotient.mk J (linP x') =
        cx' • (1 + (1 : K) • Ideal.Quotient.mk J y'_poly) := by
      have hy'_eq : Ideal.Quotient.mk J y'_poly = cx'⁻¹ • Ideal.Quotient.mk J (linP x') - 1 := by
        dsimp only [y'_poly]
        rw [map_sub, ← MvPolynomial.smul_eq_C_mul]
        have hsm : Ideal.Quotient.mk J (cx'⁻¹ • linP x') = cx'⁻¹ • Ideal.Quotient.mk J (linP x') :=
          map_smul (Ideal.Quotient.mkₐ K J) cx'⁻¹ (linP x')
        rw [hsm, hy0_one]
      rw [hy'_eq, one_smul, add_sub_cancel, smul_smul, mul_inv_cancel₀ hx'ne, one_smul]
    let Bx' : mA →ₗ[K] (mA →ₗ[K] K) :=
      { toFun := fun a =>
          { toFun := fun b => Λ ((1 + (1 : K) • Ideal.Quotient.mk J y'_poly) * a.1 * b.1)
            map_add' := fun _ _ => by simp [mul_add]
            map_smul' := fun c b => by
              change Λ (_ * a.1 * (c • b.1)) = c * _
              rw [mul_smul_comm, map_smul, smul_eq_mul] }
        map_add' := fun _ _ => by ext b; simp [mul_add, add_mul]
        map_smul' := fun c a => by
          ext b
          change Λ (_ * (c • a.1) * b.1) = c * Λ (_ * a.1 * b.1)
          rw [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul] }
    have hker_Bx' : LinearMap.ker Bx' = socM := by
      rw [← hker_eq_soc]
      ext a
      rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.ext_iff]
      exact ⟨fun h b => (proof_lem_3_2_unit_invariance (Ideal.Quotient.mk J y'_poly) hy'_mA Λ 1 a.1 a.2).mp
          (fun b' hb' => h ⟨b', hb'⟩) b.1 b.2,
        fun h b => (proof_lem_3_2_unit_invariance (Ideal.Quotient.mk J y'_poly) hy'_mA Λ 1 a.1 a.2).mpr
          (fun b' hb' => h ⟨b', hb'⟩) b.1 b.2⟩
    have hBx'_T : ∀ ξ η : Fin k × Fin m → K,
        dotProduct ξ ((hessianUMatrix (D.Fcomp q) x').mulVec η) = cx' * Bx' (T ξ) (T η) := by
      intro ξ η
      rw [hessianUMatrix_mulVec_dotProduct]
      have h3 : (linP x' * linU ξ * linU η).IsHomogeneous 3 :=
        ((linP_isHomogeneous (K := K) (k := k) (m := m) x').mul (linU_isHomogeneous ξ)).mul
          (linU_isHomogeneous η)
      have hΛ3 := hΛ 3 le_rfl _ h3
      simp only [Nat.sub_self, pow_zero, one_mul] at hΛ3
      rw [← hΛ3, map_mul (Ideal.Quotient.mk J), map_mul (Ideal.Quotient.mk J), hlinx'_mk,
        smul_mul_assoc, smul_mul_assoc, map_smul, smul_eq_mul]
      rfl
    have hker_le : LinearMap.ker (hessianUMatrix (D.Fcomp q) x').mulVecLin ≤
        LinearMap.ker (Bx'.comp T) := by
      intro η hη
      rw [LinearMap.mem_ker]
      ext b
      have hb_mem : b ∈ LinearMap.range T ⊔ socM := hrangeT_sup_soc ▸ Submodule.mem_top
      obtain ⟨_, ⟨ξ, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.mp hb_mem
      change Λ ((1 + (1 : K) • Ideal.Quotient.mk J y'_poly) * (T η).1 * ((T ξ).1 + z.1)) = 0
      rw [mul_add, map_add]
      have hz0 : (T η).1 * z.1 = 0 := by rw [mul_comm]; exact hz (T η).1 (T η).2
      rw [mul_assoc _ (T η).1 z.1, hz0, mul_zero, map_zero, add_zero]
      have h1 := hBx'_T ξ η
      have hη0 : (hessianUMatrix (D.Fcomp q) x').mulVec η = 0 := hη
      rw [hη0, dotProduct_zero] at h1
      have hB0' : Bx' (T ξ) (T η) = 0 := (mul_eq_zero.mp h1.symm).resolve_left hx'ne
      change Λ ((1 + (1 : K) • Ideal.Quotient.mk J y'_poly) * (T ξ).1 * (T η).1) = 0 at hB0'
      have hcomm : (1 + (1 : K) • Ideal.Quotient.mk J y'_poly) * (T η).1 * (T ξ).1 =
          (1 + (1 : K) • Ideal.Quotient.mk J y'_poly) * (T ξ).1 * (T η).1 := by ring
      rw [hcomm]; exact hB0'
    have hrange_eq : LinearMap.range (Bx'.comp T) = LinearMap.range Bx' := by
      apply le_antisymm (LinearMap.range_comp_le_range T Bx')
      rintro _ ⟨a, rfl⟩
      have ha_mem : a ∈ LinearMap.range T ⊔ socM := hrangeT_sup_soc ▸ Submodule.mem_top
      obtain ⟨_, ⟨ξ, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.mp ha_mem
      refine ⟨ξ, ?_⟩
      have hz0 : Bx' z = 0 := LinearMap.mem_ker.mp (hker_Bx'.symm ▸ hz)
      change Bx' (T ξ) = Bx' (T ξ + z)
      rw [map_add, hz0, add_zero]
    have hrn_Bx' := LinearMap.finrank_range_add_finrank_ker Bx'
    have hrn_Bx'T := LinearMap.finrank_range_add_finrank_ker (Bx'.comp T)
    have hrn_M := LinearMap.finrank_range_add_finrank_ker (hessianUMatrix (D.Fcomp q) x').mulVecLin
    have hker_mono : Module.finrank K (LinearMap.ker (hessianUMatrix (D.Fcomp q) x').mulVecLin) ≤
        Module.finrank K (LinearMap.ker (Bx'.comp T)) := Submodule.finrank_mono hker_le
    rw [hrange_eq] at hrn_Bx'T
    rw [hker_Bx'] at hrn_Bx'
    change Module.finrank K (LinearMap.range (hessianUMatrix (D.Fcomp q) x').mulVecLin) ≤ Module.finrank K Vq at hle_r
    change Module.finrank K (LinearMap.range (hessianUMatrix (D.Fcomp q) x').mulVecLin) = Module.finrank K Vq
    omega
  exact ⟨hconseq1, hconseq2, hconseq3⟩

/-! ### Part 5: Steps 2--3 (Length Lower Bound & Off-Line Elimination) -/

lemma cubic_step2_3_no_offline [CharZero K] [IsAlgClosed K]
    {k m : ℕ} (hk : 2 ≤ k) (hm : k ^ 3 + 11 * k ^ 2 + 12 * k < m)
    {L : Fin k → Fin 2 → K} (hL : PairwiseNonProp L)
    (D : CubicDecomp K m L) {x_gen : Fin 2 → K}
    (hx_gen : ∀ r : Fin k, x_gen 0 * L r 0 + x_gen 1 * L r 1 ≠ 0) :
    k * (m + 2) ≤ ∑ q : D.idx, schemeLen (D.comp q) ∧
    (∑ q : D.idx, schemeLen (D.comp q) = k * (m + 2) →
      ∃ (q_of : Fin k → D.idx) (c_of : Fin k → K),
        Function.Bijective q_of ∧
        (∀ s : Fin k, c_of s ≠ 0 ∧ D.pt (q_of s) = c_of s • pointVec (L s)) ∧
        (∀ s : Fin k, 2 ≤ schemeLen (D.comp (q_of s)) ∧
          (hessianUMatrix (D.Fcomp (q_of s)) x_gen).rank = schemeLen (D.comp (q_of s)) - 2) ∧
        (⨆ s : Fin k, LinearMap.range (hessianUMatrix (D.Fcomp (q_of s)) x_gen).mulVecLin) = ⊤ ∧
        ∑ s : Fin k, (hessianUMatrix (D.Fcomp (q_of s)) x_gen).rank = k * m) := by
  classical
  have hm1 : 1 ≤ m := by
    have : 0 < k ^ 3 + 11 * k ^ 2 + 12 * k := by positivity
    omega
  have hbud := lem_3_1_budget_impl hk hm1 hL D
  obtain ⟨q_of, c_of, hq_of_inj, hpt_of, hq_of_hess_ne⟩ :=
    cubic_step1_support_forcing hk hm hL D hx_gen
  have hq_of_onLine : ∀ s : Fin k, OnLine (D.pt (q_of s)) := fun s p => by
    rw [(hpt_of s).2]; simp [pointVec]
  let Simg : Finset D.idx := Finset.univ.image q_of
  let Aextra : Finset D.idx := (Finset.univ \ Simg).filter (fun q => OnLine (D.pt q))
  let Bset : Finset D.idx := (Finset.univ \ Simg).filter (fun q => ¬ OnLine (D.pt q))
  have hrank_F : (hessianUMatrix (formF (m := m) 3 L) x_gen).rank = k * m := by
    rw [hessianUMatrix_formF3, finrank_diagonal_range]
    have hall : Finset.univ.filter (fun p : Fin k × Fin m =>
        2 * (x_gen 0 * L p.1 0 + x_gen 1 * L p.1 1) ≠ 0) = Finset.univ := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact mul_ne_zero two_ne_zero (hx_gen p.1)
    rw [hall, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hrank_sum_ge : k * m ≤ ∑ q : D.idx, (hessianUMatrix (D.Fcomp q) x_gen).rank := by
    rw [← hrank_F, ← D.Fcomp_sum, hessianUMatrix_sum]
    exact matrix_rank_sum_le (fun q => hessianUMatrix (D.Fcomp q) x_gen)
  have hrank_Simg : ∀ s : Fin k,
      2 ≤ schemeLen (D.comp (q_of s)) ∧
      (hessianUMatrix (D.Fcomp (q_of s)) x_gen).rank ≤ schemeLen (D.comp (q_of s)) - 2 := fun s =>
    (lem_3_2_socle_bounds_impl hk hm1 hL D (q_of s) x_gen).1 (hq_of_onLine s) ⟨x_gen, hq_of_hess_ne s⟩
  have hrank_Aextra : ∀ q ∈ Aextra,
      (hessianUMatrix (D.Fcomp q) x_gen).rank + 1 ≤ schemeLen (D.comp q) := by
    intro q hq
    have hon : OnLine (D.pt q) := (Finset.mem_filter.mp hq).2
    have hpos := (schemeLen_pos (D.comp_local q).1).1
    by_cases hex : ∃ x' : Fin 2 → K, hessianUMatrix (D.Fcomp q) x' ≠ 0
    · have h := (lem_3_2_socle_bounds_impl hk hm1 hL D q x_gen).1 hon hex; omega
    · push Not at hex; rw [hex x_gen, Matrix.rank_zero]; omega
  have hrank_B : ∀ q ∈ Bset,
      (hessianUMatrix (D.Fcomp q) x_gen).rank ≤ schemeLen (D.comp q) := fun q hq =>
    (lem_3_2_socle_bounds_impl hk hm1 hL D q x_gen).2 (Finset.mem_filter.mp hq).2
  have hdisj_SA : Disjoint Simg Aextra := Finset.disjoint_left.mpr fun q h1 h2 =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 h1
  have hdisj_SB : Disjoint Simg Bset := Finset.disjoint_left.mpr fun q h1 h2 =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 h1
  have hdisj_AB : Disjoint Aextra Bset := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion_all : Simg ∪ (Aextra ∪ Bset) = Finset.univ := by
    ext q
    simp only [Simg, Aextra, Bset, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_univ, true_and, iff_true]
    by_cases h1 : q ∈ Finset.univ.image q_of
    · exact Or.inl h1
    · by_cases h2 : OnLine (D.pt q)
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
  have hsum_rank_le : ∑ q : D.idx, (hessianUMatrix (D.Fcomp q) x_gen).rank + 2 * k + Aextra.card ≤
      ∑ q : D.idx, schemeLen (D.comp q) := by
    have h1 : ∑ q ∈ Simg, (hessianUMatrix (D.Fcomp q) x_gen).rank + 2 * k ≤
        ∑ q ∈ Simg, schemeLen (D.comp q) := by
      rw [Finset.sum_image (fun _ _ _ _ h => hq_of_inj h),
        Finset.sum_image (fun _ _ _ _ h => hq_of_inj h)]
      have hle : ∑ s : Fin k, ((hessianUMatrix (D.Fcomp (q_of s)) x_gen).rank + 2) ≤
          ∑ s : Fin k, schemeLen (D.comp (q_of s)) :=
        Finset.sum_le_sum fun s _ => by have := hrank_Simg s; omega
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
      omega
    have h2 : ∑ q ∈ Aextra, (hessianUMatrix (D.Fcomp q) x_gen).rank + Aextra.card ≤
        ∑ q ∈ Aextra, schemeLen (D.comp q) := by
      have hle : ∑ q ∈ Aextra, ((hessianUMatrix (D.Fcomp q) x_gen).rank + 1) ≤
          ∑ q ∈ Aextra, schemeLen (D.comp q) := Finset.sum_le_sum hrank_Aextra
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hle
      exact hle
    have h3 : ∑ q ∈ Bset, (hessianUMatrix (D.Fcomp q) x_gen).rank ≤ ∑ q ∈ Bset, schemeLen (D.comp q) :=
      Finset.sum_le_sum hrank_B
    have hsplit_r : ∑ q : D.idx, (hessianUMatrix (D.Fcomp q) x_gen).rank =
        ∑ q ∈ Simg, (hessianUMatrix (D.Fcomp q) x_gen).rank +
          (∑ q ∈ Aextra, (hessianUMatrix (D.Fcomp q) x_gen).rank +
            ∑ q ∈ Bset, (hessianUMatrix (D.Fcomp q) x_gen).rank) := by
      rw [← Finset.sum_union hdisj_AB,
        ← Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hdisj_SA, hdisj_SB⟩), hunion_all]
    have hsplit_l : ∑ q : D.idx, schemeLen (D.comp q) =
        ∑ q ∈ Simg, schemeLen (D.comp q) +
          (∑ q ∈ Aextra, schemeLen (D.comp q) + ∑ q ∈ Bset, schemeLen (D.comp q)) := by
      rw [← Finset.sum_union hdisj_AB,
        ← Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hdisj_SA, hdisj_SB⟩), hunion_all]
    omega
  have hlower : k * (m + 2) ≤ ∑ q : D.idx, schemeLen (D.comp q) := by
    have : k * (m + 2) = k * m + 2 * k := by ring
    omega
  refine ⟨hlower, fun htot_eq => ?_⟩
  have hAextra_empty : Aextra = ∅ := Finset.card_eq_zero.mp (by
    have : k * (m + 2) = k * m + 2 * k := by ring
    omega)
  have hunion2 : Simg ∪ Bset = Finset.univ := by
    rw [← hunion_all, hAextra_empty, Finset.empty_union]
  have hrank_sum_eq : ∑ q : D.idx, (hessianUMatrix (D.Fcomp q) x_gen).rank = k * m := by
    have : k * (m + 2) = k * m + 2 * k := by ring
    omega
  have hrank_Simg_eq : ∀ s : Fin k,
      (hessianUMatrix (D.Fcomp (q_of s)) x_gen).rank = schemeLen (D.comp (q_of s)) - 2 := by
    intro s
    by_contra hne
    have hlt : (hessianUMatrix (D.Fcomp (q_of s)) x_gen).rank + 2 < schemeLen (D.comp (q_of s)) := by
      have := hrank_Simg s; omega
    have hsum_lt : ∑ r : Fin k, ((hessianUMatrix (D.Fcomp (q_of r)) x_gen).rank + 2) <
        ∑ r : Fin k, schemeLen (D.comp (q_of r)) :=
      Finset.sum_lt_sum (fun r _ => by have := hrank_Simg r; omega) ⟨s, Finset.mem_univ s, hlt⟩
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_lt
    rw [← Finset.sum_image (g := q_of) (f := fun q => (hessianUMatrix (D.Fcomp q) x_gen).rank)
        (fun _ _ _ _ h => hq_of_inj h),
      ← Finset.sum_image (g := q_of) (f := fun q => schemeLen (D.comp q))
        (fun _ _ _ _ h => hq_of_inj h)] at hsum_lt
    change ∑ q ∈ Simg, (hessianUMatrix (D.Fcomp q) x_gen).rank + k * 2 < ∑ q ∈ Simg, schemeLen (D.comp q) at hsum_lt
    have h3 : ∑ q ∈ Bset, (hessianUMatrix (D.Fcomp q) x_gen).rank ≤ ∑ q ∈ Bset, schemeLen (D.comp q) :=
      Finset.sum_le_sum hrank_B
    have hsplit_r : ∑ q : D.idx, (hessianUMatrix (D.Fcomp q) x_gen).rank =
        ∑ q ∈ Simg, (hessianUMatrix (D.Fcomp q) x_gen).rank +
          ∑ q ∈ Bset, (hessianUMatrix (D.Fcomp q) x_gen).rank := by
      rw [← Finset.sum_union hdisj_SB, hunion2]
    have hsplit_l : ∑ q : D.idx, schemeLen (D.comp q) =
        ∑ q ∈ Simg, schemeLen (D.comp q) + ∑ q ∈ Bset, schemeLen (D.comp q) := by
      rw [← Finset.sum_union hdisj_SB, hunion2]
    have : k * (m + 2) = k * m + 2 * k := by ring
    omega
  have hrank_B_eq : ∀ q ∈ Bset, (hessianUMatrix (D.Fcomp q) x_gen).rank = schemeLen (D.comp q) := by
    intro q hq
    by_contra hne
    have hlt : (hessianUMatrix (D.Fcomp q) x_gen).rank < schemeLen (D.comp q) := by
      have := hrank_B q hq; omega
    have hsum_lt : ∑ r ∈ Bset, (hessianUMatrix (D.Fcomp r) x_gen).rank < ∑ r ∈ Bset, schemeLen (D.comp r) :=
      Finset.sum_lt_sum (fun r hr => hrank_B r hr) ⟨q, hq, hlt⟩
    have h1 : ∑ r ∈ Simg, (hessianUMatrix (D.Fcomp r) x_gen).rank + 2 * k = ∑ r ∈ Simg, schemeLen (D.comp r) := by
      rw [Finset.sum_image (fun _ _ _ _ h => hq_of_inj h),
        Finset.sum_image (fun _ _ _ _ h => hq_of_inj h)]
      have heq : ∑ s : Fin k, ((hessianUMatrix (D.Fcomp (q_of s)) x_gen).rank + 2) =
          ∑ s : Fin k, schemeLen (D.comp (q_of s)) :=
        Finset.sum_congr rfl fun s _ => by have := hrank_Simg s; have := hrank_Simg_eq s; omega
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at heq
      omega
    have hsplit_r : ∑ r : D.idx, (hessianUMatrix (D.Fcomp r) x_gen).rank =
        ∑ r ∈ Simg, (hessianUMatrix (D.Fcomp r) x_gen).rank + ∑ r ∈ Bset, (hessianUMatrix (D.Fcomp r) x_gen).rank := by
      rw [← Finset.sum_union hdisj_SB, hunion2]
    have hsplit_l : ∑ r : D.idx, schemeLen (D.comp r) =
        ∑ r ∈ Simg, schemeLen (D.comp r) + ∑ r ∈ Bset, schemeLen (D.comp r) := by
      rw [← Finset.sum_union hdisj_SB, hunion2]
    have : k * (m + 2) = k * m + 2 * k := by ring
    omega
  let Vq : D.idx → Submodule K (Fin k × Fin m → K) := fun q =>
    LinearMap.range (hessianUMatrix (D.Fcomp q) x_gen).mulVecLin
  have hVq_top : (⨆ q : D.idx, Vq q) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hle : LinearMap.range (hessianUMatrix (formF (m := m) 3 L) x_gen).mulVecLin ≤ ⨆ q : D.idx, Vq q := by
      rw [← D.Fcomp_sum, hessianUMatrix_sum]
      simpa [Vq] using matrix_range_sum_le Finset.univ (fun q => hessianUMatrix (D.Fcomp q) x_gen)
    have h1 : k * m ≤ Module.finrank K ↥(⨆ q : D.idx, Vq q) := by
      rw [← hrank_F]; exact Submodule.finrank_mono hle
    have h2 : Module.finrank K ↥(⨆ q : D.idx, Vq q) ≤ Module.finrank K (Fin k × Fin m → K) :=
      Submodule.finrank_le _
    rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h2 ⊢
    omega
  have hVq_sum : ∑ q : D.idx, Module.finrank K (Vq q) = Module.finrank K (Fin k × Fin m → K) := by
    rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact hrank_sum_eq
  have hVq_le_W : ∀ q : D.idx, Vq q ≤ compUImage (D.Fcomp q) := fun q =>
    range_hessianUMatrix_le_compUImage ((MvPolynomial.mem_homogeneousSubmodule 3 _).mp (D.Fcomp_homog q)) x_gen
  -- Step 3: Eliminate `Bset`!
  have hBset_empty : Bset = ∅ := by
    by_contra hne
    obtain ⟨q₀, hq₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hF3 : (D.Fcomp q₀).IsHomogeneous 3 :=
      (MvPolynomial.mem_homogeneousSubmodule 3 _).mp (D.Fcomp_homog q₀)
    have hlen_q0 : Module.finrank K (Vq q₀) = schemeLen (D.comp q₀) := hrank_B_eq q₀ hq₀
    have hV_eq_W : Vq q₀ = compUImage (D.Fcomp q₀) :=
      Submodule.eq_of_le_of_finrank_eq (hVq_le_W q₀) (by
        have h1 := hbud.1 q₀
        have h2 := Submodule.finrank_mono (hVq_le_W q₀)
        unfold compUDim at h1
        omega)
    have hprojU_inj : ∀ g ∈ essentialSpace (D.Fcomp q₀), projU g = 0 → g = 0 := by
      have hEq_fin : FiniteDimensional K (essentialSpace (D.Fcomp q₀)) :=
        FiniteDimensional.of_injective (Submodule.inclusion (essentialSpace_le_homog1 hF3))
          (Submodule.inclusion_injective _)
      have _ : FiniteDimensional K ↥(essentialSpace (D.Fcomp q₀) ⊔ Submodule.span K {linVec (D.pt q₀)}) := by
        have hle : essentialSpace (D.Fcomp q₀) ⊔ Submodule.span K {linVec (D.pt q₀)} ≤
            MvPolynomial.homogeneousSubmodule (VarIdx k m) K 1 := by
          apply sup_le (essentialSpace_le_homog1 hF3)
          rw [Submodule.span_singleton_le_iff_mem, MvPolynomial.mem_homogeneousSubmodule]
          exact linVec_isHomogeneous (D.pt q₀)
        exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
      have hEq_le : Module.finrank K (essentialSpace (D.Fcomp q₀)) ≤ schemeLen (D.comp q₀) :=
        le_trans (Submodule.finrank_mono le_sup_left) (finrank_essentialSpace_sup_pt_le D q₀)
      let fEq := projU.comp (essentialSpace (D.Fcomp q₀)).subtype
      have hrn := LinearMap.finrank_range_add_finrank_ker fEq
      have hrange : LinearMap.range fEq = compUImage (D.Fcomp q₀) := by
        ext u; simp [fEq, compUImage, LinearMap.mem_range, Submodule.mem_map]
      rw [hrange, ← hV_eq_W] at hrn
      have hker_bot : LinearMap.ker fEq = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      intro g hg hg0
      have hmem : (⟨g, hg⟩ : essentialSpace (D.Fcomp q₀)) ∈ LinearMap.ker fEq := hg0
      rw [hker_bot] at hmem
      exact congrArg Subtype.val hmem
    let Wother0 := ⨆ r ∈ Finset.univ.erase q₀, Vq r
    have hdisj0 := disjoint_of_iSup_eq_top_of_sum_finrank_eq Vq hVq_top hVq_sum q₀
    have hsup0 : Vq q₀ ⊔ Wother0 = ⊤ := by
      rw [← hVq_top]
      apply le_antisymm
      · exact sup_le (le_iSup Vq q₀) (iSup₂_le fun r _ => le_iSup Vq r)
      · refine iSup_le fun r => ?_
        by_cases hr : r = q₀
        · subst hr; exact le_sup_left
        · exact le_trans (le_iSup₂_of_le r (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩) le_rfl) le_sup_right
    have hex_eta : ∀ a : VarIdx k m, ∃ η ∈ orthSub Wother0,
        apolarAct (MvPolynomial.X a - linU η) (D.Fcomp q₀) = 0 := by
      intro a
      let fEqV : essentialSpace (D.Fcomp q₀) →ₗ[K] Vq q₀ :=
        { toFun := fun g => ⟨projU g.1, hV_eq_W.symm ▸ Submodule.mem_map_of_mem g.2⟩
          map_add' := fun _ _ => by apply Subtype.ext; simp
          map_smul' := fun _ _ => by apply Subtype.ext; simp }
      have hfEqV_bij : Function.Bijective fEqV :=
        ⟨by rw [injective_iff_map_eq_zero]; intro ⟨g, hg⟩ hg0; exact Subtype.ext (hprojU_inj g hg (congrArg Subtype.val hg0)),
         fun ⟨u, hu⟩ => by
           obtain ⟨g, hg, rfl⟩ := hV_eq_W ▸ hu
           exact ⟨⟨g, hg⟩, rfl⟩⟩
      let eEqV := LinearEquiv.ofBijective fEqV hfEqV_bij
      let φa : essentialSpace (D.Fcomp q₀) →ₗ[K] K :=
        { toFun := fun g => MvPolynomial.constantCoeff (apolarAct (MvPolynomial.X a) g.1)
          map_add' := fun _ _ => by simp [apolarAct_add_right]
          map_smul' := fun c g => by simp [apolarAct_smul_right, MvPolynomial.constantCoeff_smul] }
      let ψV : Vq q₀ →ₗ[K] K := φa.comp eEqV.symm.toLinearMap
      have hcompl : IsCompl (Vq q₀) Wother0 := ⟨hdisj0, codisjoint_iff.mpr hsup0⟩
      let ψU : (Fin k × Fin m → K) →ₗ[K] K := ψV.comp (Submodule.projectionOnto (Vq q₀) Wother0 hcompl)
      let η : Fin k × Fin m → K := fun p => ψU (Pi.single p 1)
      have hη_dot : ∀ u : Fin k × Fin m → K, dotProduct η u = ψU u := fun u => by
        have hu_eq : u = ∑ p : Fin k × Fin m, u p • Pi.single p (1 : K) := by
          ext p'; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hu_eq]
        rw [map_sum]
        simp only [map_smul, smul_eq_mul, dotProduct, η]
        exact Finset.sum_congr rfl fun p _ => mul_comm _ _
      refine ⟨η, mem_orthSub.mpr ?_, ?_⟩
      · intro u hu
        rw [hη_dot]
        change ψV (Submodule.projectionOnto (Vq q₀) Wother0 hcompl u) = 0
        rw [Submodule.projectionOnto_apply_right hcompl ⟨u, hu⟩, map_zero]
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
        change φa ⟨g, hg⟩ = ψV (Submodule.projectionOnto (Vq q₀) Wother0 hcompl (projU g))
        have hmem : projU g ∈ Vq q₀ := hV_eq_W.symm ▸ Submodule.mem_map_of_mem hg
        rw [Submodule.projectionOnto_apply_left hcompl ⟨projU g, hmem⟩]
        have heq : eEqV ⟨g, hg⟩ = ⟨projU g, hmem⟩ := rfl
        change φa ⟨g, hg⟩ = φa (eEqV.symm ⟨projU g, hmem⟩)
        rw [← heq, LinearEquiv.symm_apply_apply]
    let VS : Submodule K (Fin k × Fin m → K) := ⨆ s : Fin k, Vq (q_of s)
    have hVq0_le_VS : Vq q₀ ≤ VS := by
      rw [← orthSub_orthSub VS]
      intro u hu
      rw [mem_orthSub]
      intro ξ hξ
      rw [dotProduct_comm]
      suffices h0 : apolarAct (linU ξ) (D.Fcomp q₀) = 0 by
        exact (apolarAct_linU_eq_zero_iff_compUImage hF3 ξ).mp h0 u (hV_eq_W ▸ hu)
      have hdeg2 : (apolarAct (linU ξ) (D.Fcomp q₀)).IsHomogeneous 2 :=
        apolarAct_isHomogeneous (linU_isHomogeneous ξ) hF3
      apply apolarAct_eq_zero_of_all_deg_eq_zero hdeg2
      intro g hg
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
        rw [hα_eq]; congr 1; ext x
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
      suffices hab0 : apolarAct (MvPolynomial.X a * MvPolynomial.X b) (apolarAct (linU ξ) (D.Fcomp q₀)) = 0 by
        rw [hab0, smul_zero]
      obtain ⟨η, hη_other, hη_eq⟩ := hex_eta a
      obtain ⟨ζ, _, hζ_eq⟩ := hex_eta b
      have hstep1 : apolarAct (MvPolynomial.X a) (D.Fcomp q₀) = apolarAct (linU η) (D.Fcomp q₀) :=
        sub_eq_zero.mp (by rw [← apolarAct_sub_left]; exact hη_eq)
      have hstep2 : apolarAct (MvPolynomial.X b) (D.Fcomp q₀) = apolarAct (linU ζ) (D.Fcomp q₀) :=
        sub_eq_zero.mp (by rw [← apolarAct_sub_left]; exact hζ_eq)
      have hrew : apolarAct (MvPolynomial.X a * MvPolynomial.X b) (apolarAct (linU ξ) (D.Fcomp q₀)) =
          apolarAct (linU ξ * linU η * linU ζ) (D.Fcomp q₀) := by
        rw [← apolarAct_mul, show MvPolynomial.X a * MvPolynomial.X b * linU ξ =
            (MvPolynomial.X b * linU ξ) * MvPolynomial.X a by ring, apolarAct_mul, hstep1,
          ← apolarAct_mul, show MvPolynomial.X b * linU ξ * linU η =
            (linU ξ * linU η) * MvPolynomial.X b by ring, apolarAct_mul, hstep2, ← apolarAct_mul]
      rw [hrew]
      have hsum_zero : ∑ r : D.idx, apolarAct (linU ξ * linU η * linU ζ) (D.Fcomp r) = 0 := by
        rw [← apolarAct_sum_right, D.Fcomp_sum]
        exact apolarAct_linU_linU_linU_formF3 L ξ η ζ
      have hother_zero : ∀ r : D.idx, r ≠ q₀ → apolarAct (linU ξ * linU η * linU ζ) (D.Fcomp r) = 0 := by
        intro r hrq0
        have hr_mem : r ∈ Simg ∪ Bset := hunion2.symm ▸ Finset.mem_univ r
        rcases Finset.mem_union.mp hr_mem with hrS | hrB
        · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hrS
          have hξ_s : ξ ∈ orthSub (Vq (q_of s)) :=
            mem_orthSub.mpr fun w hw => mem_orthSub.mp hξ w (Submodule.mem_iSup_of_mem s hw)
          exact (cubic_target_socle_props D (q_of s) s (hpt_of s).1 (hpt_of s).2 (hx_gen s)
            (hrank_Simg s).1 (hrank_Simg_eq s)).1 ξ hξ_s η ζ
        · have hFr3 : (D.Fcomp r).IsHomogeneous 3 :=
            (MvPolynomial.mem_homogeneousSubmodule 3 _).mp (D.Fcomp_homog r)
          have hVr_eq : Vq r = compUImage (D.Fcomp r) :=
            Submodule.eq_of_le_of_finrank_eq (hVq_le_W r) (by
              have h1 : Module.finrank K (Vq r) = schemeLen (D.comp r) := hrank_B_eq r hrB
              have h2 := hbud.1 r
              have h3 := Submodule.finrank_mono (hVq_le_W r)
              unfold compUDim at h2
              omega)
          rw [show linU ξ * linU η * linU ζ = (linU ξ * linU ζ) * linU η by ring, apolarAct_mul]
          have h0 : apolarAct (linU η) (D.Fcomp r) = 0 := by
            rw [apolarAct_linU_eq_zero_iff_compUImage hFr3]
            intro w hw
            exact mem_orthSub.mp hη_other w (Submodule.mem_iSup_of_mem r (Submodule.mem_iSup_of_mem
              (Finset.mem_erase.mpr ⟨hrq0, Finset.mem_univ r⟩) (hVr_eq.symm ▸ hw)))
          rw [h0, apolarAct_zero_right]
      rw [Finset.sum_eq_single q₀ (fun r _ hrq0 => hother_zero r hrq0)
        (fun h => (h (Finset.mem_univ q₀)).elim)] at hsum_zero
      exact hsum_zero
    have hVS_le : VS ≤ Wother0 := by
      refine iSup_le fun s => ?_
      have hne : q_of s ≠ q₀ := fun h =>
        (Finset.disjoint_left.mp hdisj_SB) (Finset.mem_image_of_mem q_of (Finset.mem_univ s)) (h ▸ hq₀)
      exact le_iSup₂_of_le (q_of s) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩) le_rfl
    have hbot : Vq q₀ = ⊥ :=
      le_bot_iff.mp (disjoint_iff.mp hdisj0 ▸ le_inf le_rfl (le_trans hVq0_le_VS hVS_le))
    have hpos0 : 1 ≤ schemeLen (D.comp q₀) := (schemeLen_pos (D.comp_local q₀).1).1
    rw [hbot, finrank_bot] at hlen_q0
    omega
  have hq_of_surj : Function.Surjective q_of := by
    intro q
    have hunion3 : Simg = Finset.univ := by
      rw [← hunion2, hBset_empty, Finset.union_empty]
    have hmem : q ∈ Simg := hunion3.symm ▸ Finset.mem_univ q
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hmem
    exact ⟨s, hs⟩
  have hq_bij : Function.Bijective q_of := ⟨hq_of_inj, hq_of_surj⟩
  let eQ : Fin k ≃ D.idx := Equiv.ofBijective q_of hq_bij
  have hsum_Fcomp : ∑ r : Fin k, D.Fcomp (q_of r) = formF (m := m) 3 L :=
    (eQ.sum_comp D.Fcomp).trans D.Fcomp_sum
  refine ⟨q_of, c_of, hq_bij, hpt_of, fun s => ⟨(hrank_Simg s).1, hrank_Simg_eq s⟩, ?_, ?_⟩
  · rw [← hVq_top]
    apply le_antisymm (iSup_le fun s => le_iSup Vq (q_of s))
    refine iSup_le fun q => ?_
    obtain ⟨s, rfl⟩ := hq_of_surj q
    exact le_iSup (fun s => Vq (q_of s)) s
  · have hsum_q : ∑ s : Fin k, (hessianUMatrix (D.Fcomp (q_of s)) x_gen).rank =
        ∑ q : D.idx, (hessianUMatrix (D.Fcomp q) x_gen).rank :=
      eQ.sum_comp (fun q => (hessianUMatrix (D.Fcomp q) x_gen).rank)
    rw [hsum_q, hrank_sum_eq]

/-! ### Part 6: Step 4 (Block Decomposition & Local Gorenstein `(1, m, 1)`) -/

lemma cubic_step4_local_gorenstein [CharZero K] [IsAlgClosed K]
    {k m : ℕ} (hm1 : 1 ≤ m) {L : Fin k → Fin 2 → K}
    (s : Fin k) (I : Ideal (MvPolynomial (VarIdx k m) K)) (F : MvPolynomial (VarIdx k m) K)
    (hloc : IsLocalSchemeAt I (pointVec (L s)))
    (hlen : schemeLen I = m + 2)
    (hF3 : F.IsHomogeneous 3) (hFap : IsApolar I F)
    (hHess : ∀ x' : Fin 2 → K, hessianUMatrix F x' =
      Matrix.diagonal (fun p : Fin k × Fin m =>
        if p.1 = s then 2 * (x' 0 * L s 0 + x' 1 * L s 1) else 0))
    (hPi03 : ∀ ξ η ζ : Fin k × Fin m → K, apolarAct (linU ξ * linU η * linU ζ) F = 0) :
    IsLocalGorenstein1m1 I (pointVec (L s)) m := by
  intro y₀ hy₀_mem hy₀_ev
  have hy₀_hom : y₀.IsHomogeneous 1 := (MvPolynomial.mem_homogeneousSubmodule 1 y₀).mp hy₀_mem
  have hnzd := localScheme_nzd hloc hy₀_hom hy₀_ev
  obtain ⟨hlocA, hfinA, hmA_iff, hmA_fin, hnilp⟩ := localScheme_isLocalRing hloc hy₀_hom hy₀_ev
  let J := I ⊔ Ideal.span ({y₀ - 1} : Set (MvPolynomial (VarIdx k m) K))
  let A := MvPolynomial (VarIdx k m) K ⧸ J
  let _ := hlocA
  have hfinA_eq : Module.finrank K A = m + 2 := hfinA.trans hlen
  have _ : FiniteDimensional K A := Module.finite_of_finrank_pos (by omega)
  let mA : Submodule K A := (IsLocalRing.maximalIdeal A).restrictScalars K
  have hmA_fin' : Module.finrank K mA = m + 1 := by
    change Module.finrank K mA + 1 = schemeLen I at hmA_fin; omega
  obtain ⟨Λ, hΛ⟩ := exists_local_duality_functional hloc.1 hy₀_hom hnzd hF3 hFap
  let y0P : Fin 2 → K := fun a => y₀.coeff (Finsupp.single (Sum.inl a) 1)
  let γ : Fin k × Fin m → K := fun p => y₀.coeff (Finsupp.single (Sum.inr p) 1)
  have hy₀_split : y₀ = linP y0P + linU γ := by
    conv_lhs => rw [isHomogeneous_one_eq_sum hy₀_hom]
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    rfl
  have hy0P_ev : y0P 0 * L s 0 + y0P 1 * L s 1 = 1 := by
    have := hy₀_ev
    rw [hy₀_split, map_add, eval_linP, eval_linU] at this
    simpa [pointVec] using this
  let Ts : (Fin m → K) →ₗ[K] mA :=
    { toFun := fun v =>
        ⟨Ideal.Quotient.mk J (linU (fun p => if p.1 = s then v p.2 else 0)),
          (hmA_iff _).mpr (by simp [eval_linU, pointVec])⟩
      map_add' := fun v1 v2 => by
        apply Subtype.ext
        have hfun : (fun p : Fin k × Fin m => if p.1 = s then (v1 + v2) p.2 else 0) =
            (fun p => if p.1 = s then v1 p.2 else 0) + (fun p => if p.1 = s then v2 p.2 else 0) := by
          ext p; by_cases hp : p.1 = s <;> simp [hp]
        change Ideal.Quotient.mk J (linU _) = _
        rw [hfun, linU_add, map_add]; rfl
      map_smul' := fun c v => by
        apply Subtype.ext
        have hfun : (fun p : Fin k × Fin m => if p.1 = s then (c • v) p.2 else 0) =
            c • (fun p => if p.1 = s then v p.2 else 0) := by
          ext p; by_cases hp : p.1 = s <;> simp [hp]
        change Ideal.Quotient.mk J (linU _) = c • _
        rw [hfun, linU_smul, ← MvPolynomial.smul_eq_C_mul]
        exact map_smul (Ideal.Quotient.mkₐ K J) c _ }
  have hpair_Ts : ∀ v w : Fin m → K, Λ ((Ts v).1 * (Ts w).1) = 2 * dotProduct v w := by
    intro v w
    let ξv : Fin k × Fin m → K := fun p => if p.1 = s then v p.2 else 0
    let ηw : Fin k × Fin m → K := fun p => if p.1 = s then w p.2 else 0
    have h2 : (linU ξv * linU ηw).IsHomogeneous 2 :=
      (linU_isHomogeneous ξv).mul (linU_isHomogeneous ηw)
    have hΛ2 := hΛ 2 (by norm_num) _ h2
    simp only [Nat.reduceSub, pow_one] at hΛ2
    change Λ (Ideal.Quotient.mk J (linU ξv) * Ideal.Quotient.mk J (linU ηw)) = 2 * dotProduct v w
    rw [← map_mul, hΛ2, hy₀_split, add_mul, apolarAct_add_left, map_add]
    have hγ0 : apolarAct (linU γ * (linU ξv * linU ηw)) F = 0 := by
      rw [← mul_assoc]; exact hPi03 γ ξv ηw
    rw [hγ0, map_zero, add_zero, ← mul_assoc, ← hessianUMatrix_mulVec_dotProduct, hHess y0P]
    simp only [dotProduct, Matrix.mulVec_diagonal, hy0P_ev, mul_one, Finset.mul_sum]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
    · refine Finset.sum_congr rfl fun i _ => by simp [ξv, ηw]; ring
    · intro r _ hrs; refine Finset.sum_eq_zero fun i _ => by simp [ξv, hrs]
    · intro h; exact (h (Finset.mem_univ s)).elim
  have hTs_cube_zero : ∀ u v w : Fin m → K, Λ ((Ts u).1 * (Ts v).1 * (Ts w).1) = 0 := by
    intro u v w
    let ξu : Fin k × Fin m → K := fun p => if p.1 = s then u p.2 else 0
    let ξv : Fin k × Fin m → K := fun p => if p.1 = s then v p.2 else 0
    let ξw : Fin k × Fin m → K := fun p => if p.1 = s then w p.2 else 0
    have h3 : (linU ξu * linU ξv * linU ξw).IsHomogeneous 3 :=
      ((linU_isHomogeneous ξu).mul (linU_isHomogeneous ξv)).mul (linU_isHomogeneous ξw)
    have hΛ3 := hΛ 3 le_rfl _ h3
    simp only [Nat.sub_self, pow_zero, one_mul] at hΛ3
    change Λ (Ideal.Quotient.mk J (linU ξu) * Ideal.Quotient.mk J (linU ξv) * Ideal.Quotient.mk J (linU ξw)) = 0
    rw [← map_mul, ← map_mul, hΛ3, hPi03 ξu ξv ξw, map_zero]
  let socId : Ideal A := (⊥ : Ideal A).colon (IsLocalRing.maximalIdeal A) ⊓ IsLocalRing.maximalIdeal A
  have hsoc_mem_iff : ∀ a : A, a ∈ socId ↔ a ∈ IsLocalRing.maximalIdeal A ∧ ∀ b ∈ IsLocalRing.maximalIdeal A, a * b = 0 := by
    intro a
    simp only [socId, Ideal.mem_inf, Submodule.mem_colon, Ideal.mem_bot, smul_eq_mul, SetLike.mem_coe]
    tauto
  have hmA_ne : IsLocalRing.maximalIdeal A ≠ ⊥ := by
    intro hbot
    have h0 : Module.finrank K mA = 0 := by
      change Module.finrank K ((IsLocalRing.maximalIdeal A).restrictScalars K) = 0
      rw [hbot]; exact finrank_bot K A
    omega
  obtain ⟨s_soc, hs_mA, hs_ne, hs_mul⟩ := exists_nonzero_socle_of_isLocalRing hnilp hmA_ne
  have hsoc_pos : 1 ≤ Module.finrank K (socId.restrictScalars K) := by
    have hmem : s_soc ∈ socId.restrictScalars K := (hsoc_mem_iff s_soc).mpr ⟨hs_mA, hs_mul⟩
    have hbot : socId.restrictScalars K ≠ ⊥ := fun hb => hs_ne (by rw [hb] at hmem; exact hmem)
    exact Nat.pos_of_ne_zero (fun h0 => hbot (Submodule.finrank_eq_zero.mp h0))
  let B0 : mA →ₗ[K] (mA →ₗ[K] K) :=
    { toFun := fun a =>
        { toFun := fun b => Λ (a.1 * b.1)
          map_add' := fun _ _ => by simp [mul_add]
          map_smul' := fun c b => by
            change Λ (a.1 * (c • b.1)) = c * Λ (a.1 * b.1)
            rw [mul_smul_comm, map_smul, smul_eq_mul] }
      map_add' := fun _ _ => by ext b; simp [add_mul]
      map_smul' := fun c a => by
        ext b
        change Λ ((c • a.1) * b.1) = c * Λ (a.1 * b.1)
        rw [smul_mul_assoc, map_smul, smul_eq_mul] }
  have hB0Ts_inj : Function.Injective (B0.comp Ts) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    funext i
    have h0 : B0 (Ts v) (Ts (Pi.single i 1)) = 0 := LinearMap.congr_fun hv (Ts (Pi.single i 1))
    change Λ ((Ts v).1 * (Ts (Pi.single i 1)).1) = 0 at h0
    rw [hpair_Ts, dotProduct_single, mul_one] at h0
    exact (mul_eq_zero.mp h0).resolve_left two_ne_zero
  have hTs_inj : Function.Injective Ts := Function.Injective.of_comp (f := B0) hB0Ts_inj
  have hrange_B0_ge : m ≤ Module.finrank K (LinearMap.range B0) := by
    have h1 : m = Module.finrank K (LinearMap.range (B0.comp Ts)) := by
      rw [← (LinearEquiv.ofInjective (B0.comp Ts) hB0Ts_inj).finrank_eq, Module.finrank_pi, Fintype.card_fin]
    exact le_trans (le_of_eq h1) (Submodule.finrank_mono (LinearMap.range_comp_le_range Ts B0))
  let socSub : Submodule K mA := (socId.restrictScalars K).comap mA.subtype
  have hsocSub_fin : Module.finrank K socSub = Module.finrank K (socId.restrictScalars K) := by
    have e : socSub ≃ₗ[K] (socId.restrictScalars K) :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨⟨y.1, ((hsoc_mem_iff y.1).mp y.2).1⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  have hsocSub_le_ker : socSub ≤ LinearMap.ker B0 := by
    intro a ha
    rw [LinearMap.mem_ker]; ext b
    change Λ (a.1 * b.1) = 0
    rw [((hsoc_mem_iff a.1).mp ha).2 b.1 b.2, map_zero]
  have hrn_B0 := LinearMap.finrank_range_add_finrank_ker B0
  have hsoc_le_ker : Module.finrank K socSub ≤ Module.finrank K (LinearMap.ker B0) :=
    Submodule.finrank_mono hsocSub_le_ker
  have hsoc_fin1 : Module.finrank K (socId.restrictScalars K) = 1 := by omega
  have hker_eq_soc : LinearMap.ker B0 = socSub := by
    symm; exact Submodule.eq_of_le_of_finrank_eq hsocSub_le_ker (by omega)
  have hdisj_Ts_soc : LinearMap.range Ts ⊓ socSub = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro a ⟨⟨v, rfl⟩, hsoc⟩
    have hv0 : v = 0 := by
      apply hB0Ts_inj
      rw [map_zero]
      have hker : Ts v ∈ LinearMap.ker B0 := hker_eq_soc.symm ▸ hsoc
      exact LinearMap.mem_ker.mp hker
    rw [hv0, map_zero]
  have hsup_Ts_soc : LinearMap.range Ts ⊔ socSub = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range Ts) socSub
    have hTs_fin : Module.finrank K (LinearMap.range Ts) = m := by
      rw [← (LinearEquiv.ofInjective Ts hTs_inj).finrank_eq, Module.finrank_pi, Fintype.card_fin]
    rw [hdisj_Ts_soc, finrank_bot, add_zero, hTs_fin] at hadd
    omega
  have hmA_sq_le_soc : IsLocalRing.maximalIdeal A ^ 2 ≤ socId := by
    rw [sq, Ideal.mul_le]
    intro a ha b hb
    have ha_mem : (⟨a, ha⟩ : mA) ∈ LinearMap.range Ts ⊔ socSub := hsup_Ts_soc ▸ Submodule.mem_top
    have hb_mem : (⟨b, hb⟩ : mA) ∈ LinearMap.range Ts ⊔ socSub := hsup_Ts_soc ▸ Submodule.mem_top
    obtain ⟨_, ⟨v, hv⟩, za, hza, hab1⟩ := Submodule.mem_sup.mp ha_mem
    obtain ⟨_, ⟨w, hw⟩, zb, hzb, hab2⟩ := Submodule.mem_sup.mp hb_mem
    have ha_eq : a = (Ts v).1 + za.1 := (congrArg Subtype.val hab1).symm.trans (by rw [hv]; rfl)
    have hb_eq : b = (Ts w).1 + zb.1 := (congrArg Subtype.val hab2).symm.trans (by rw [hw]; rfl)
    have hab_eq : a * b = (Ts v).1 * (Ts w).1 := by
      rw [ha_eq, hb_eq]
      have h1 : za.1 * (Ts w).1 = 0 := ((hsoc_mem_iff za.1).mp hza).2 (Ts w).1 (Ts w).2
      have h2 : (Ts v).1 * zb.1 = 0 := by rw [mul_comm]; exact ((hsoc_mem_iff zb.1).mp hzb).2 (Ts v).1 (Ts v).2
      have h3 : za.1 * zb.1 = 0 := ((hsoc_mem_iff za.1).mp hza).2 zb.1 zb.2
      calc ((Ts v).1 + za.1) * ((Ts w).1 + zb.1)
          = (Ts v).1 * (Ts w).1 + (Ts v).1 * zb.1 + za.1 * (Ts w).1 + za.1 * zb.1 := by ring
        _ = (Ts v).1 * (Ts w).1 := by rw [h1, h2, h3]; ring
    have hprod_mA : (Ts v).1 * (Ts w).1 ∈ IsLocalRing.maximalIdeal A :=
      (IsLocalRing.maximalIdeal A).mul_mem_left _ (Ts w).2
    have hp_mem : (⟨(Ts v).1 * (Ts w).1, hprod_mA⟩ : mA) ∈ LinearMap.range Ts ⊔ socSub :=
      hsup_Ts_soc ▸ Submodule.mem_top
    obtain ⟨_, ⟨u, hu⟩, z, hz, hp_eq⟩ := Submodule.mem_sup.mp hp_mem
    have hp_val : (Ts v).1 * (Ts w).1 = (Ts u).1 + z.1 :=
      (congrArg Subtype.val hp_eq).symm.trans (by rw [hu]; rfl)
    have hu0 : u = 0 := by
      funext i
      have h0 := hTs_cube_zero v w (Pi.single i 1)
      rw [hp_val, add_mul, map_add] at h0
      have hz0 : z.1 * (Ts (Pi.single i 1)).1 = 0 :=
        ((hsoc_mem_iff z.1).mp hz).2 _ (Ts (Pi.single i 1)).2
      rw [hz0, map_zero, add_zero, hpair_Ts, dotProduct_single, mul_one] at h0
      exact (mul_eq_zero.mp h0).resolve_left two_ne_zero
    rw [hab_eq, hp_val, hu0, map_zero]
    have hz' : z.1 ∈ socId := hz
    simpa using hz'
  have hmA_sq_eq_soc : IsLocalRing.maximalIdeal A ^ 2 = socId := by
    let i0 : Fin m := ⟨0, hm1⟩
    have hmem_sq : (Ts (Pi.single i0 1)).1 * (Ts (Pi.single i0 1)).1 ∈
        (IsLocalRing.maximalIdeal A ^ 2).restrictScalars K := by
      change (Ts (Pi.single i0 1)).1 * (Ts (Pi.single i0 1)).1 ∈ IsLocalRing.maximalIdeal A ^ 2
      rw [sq]; exact Ideal.mul_mem_mul (Ts (Pi.single i0 1)).2 (Ts (Pi.single i0 1)).2
    have hne_sq : (Ts (Pi.single i0 1)).1 * (Ts (Pi.single i0 1)).1 ≠ 0 := by
      intro h0
      have h2 := hpair_Ts (Pi.single i0 1) (Pi.single i0 1)
      rw [h0, map_zero, dotProduct_single, Pi.single_eq_same, mul_one, mul_one] at h2
      exact two_ne_zero (by simpa using h2.symm)
    have hfin_pos : 1 ≤ Module.finrank K ((IsLocalRing.maximalIdeal A ^ 2).restrictScalars K) := by
      have hbot : (IsLocalRing.maximalIdeal A ^ 2).restrictScalars K ≠ ⊥ := fun hb =>
        hne_sq (by rw [hb] at hmem_sq; exact hmem_sq)
      exact Nat.pos_of_ne_zero (fun h0 => hbot (Submodule.finrank_eq_zero.mp h0))
    have hle_sub : (IsLocalRing.maximalIdeal A ^ 2).restrictScalars K ≤ socId.restrictScalars K := hmA_sq_le_soc
    have hfin_le := Submodule.finrank_mono hle_sub
    have heq_sub : (IsLocalRing.maximalIdeal A ^ 2).restrictScalars K = socId.restrictScalars K :=
      Submodule.eq_of_le_of_finrank_eq hle_sub (by omega)
    ext x; exact SetLike.ext_iff.mp heq_sub x
  have hmA_cube_bot : IsLocalRing.maximalIdeal A ^ 3 = ⊥ := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, hmA_sq_eq_soc, ← le_bot_iff, Ideal.mul_le]
    intro a ha b hb
    exact ((hsoc_mem_iff a).mp ha).2 b hb
  have hpow1 : IsLocalRing.maximalIdeal A ^ 1 = IsLocalRing.maximalIdeal A := pow_one _
  have hhilb0 : localHilbFn K A (IsLocalRing.maximalIdeal A) 0 = 1 := by
    unfold localHilbFn
    have h0 : (IsLocalRing.maximalIdeal A ^ 0).restrictScalars K = ⊤ := by
      rw [Submodule.pow_zero, Ideal.one_eq_top]; rfl
    have hq := Submodule.finrank_quotient_add_finrank
      (((IsLocalRing.maximalIdeal A ^ 1).restrictScalars K).comap
        ((IsLocalRing.maximalIdeal A ^ 0).restrictScalars K).subtype)
    have hcomap_fin : Module.finrank K
        (((IsLocalRing.maximalIdeal A ^ 1).restrictScalars K).comap
          ((IsLocalRing.maximalIdeal A ^ 0).restrictScalars K).subtype) = m + 1 := by
      have e : (((IsLocalRing.maximalIdeal A ^ 1).restrictScalars K).comap
          ((IsLocalRing.maximalIdeal A ^ 0).restrictScalars K).subtype) ≃ₗ[K] mA :=
        { toFun := fun x => ⟨x.1.1, (SetLike.ext_iff.mp hpow1 x.1.1).mp x.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun y => ⟨⟨y.1, by rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top⟩,
            (SetLike.ext_iff.mp hpow1 y.1).mpr y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [e.finrank_eq, hmA_fin']
    have htop_fin : Module.finrank K ((IsLocalRing.maximalIdeal A ^ 0).restrictScalars K) = m + 2 := by
      rw [h0, finrank_top, hfinA_eq]
    change localHilbFn K A (IsLocalRing.maximalIdeal A) 0 + Module.finrank K _ = _ at hq
    unfold localHilbFn at hq
    omega
  have hhilb1 : localHilbFn K A (IsLocalRing.maximalIdeal A) 1 = m := by
    unfold localHilbFn
    have hq := Submodule.finrank_quotient_add_finrank
      (((IsLocalRing.maximalIdeal A ^ 2).restrictScalars K).comap
        ((IsLocalRing.maximalIdeal A ^ 1).restrictScalars K).subtype)
    have h1_fin : Module.finrank K ((IsLocalRing.maximalIdeal A ^ 1).restrictScalars K) = m + 1 := by
      rw [hpow1]; exact hmA_fin'
    have h2_fin : Module.finrank K
        (((IsLocalRing.maximalIdeal A ^ 2).restrictScalars K).comap
          ((IsLocalRing.maximalIdeal A ^ 1).restrictScalars K).subtype) = 1 := by
      have e : (((IsLocalRing.maximalIdeal A ^ 2).restrictScalars K).comap
          ((IsLocalRing.maximalIdeal A ^ 1).restrictScalars K).subtype) ≃ₗ[K] socId.restrictScalars K :=
        { toFun := fun x => ⟨x.1.1, (SetLike.ext_iff.mp hmA_sq_eq_soc x.1.1).mp x.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun y => ⟨⟨y.1, by rw [hpow1]; exact ((hsoc_mem_iff y.1).mp y.2).1⟩,
            (SetLike.ext_iff.mp hmA_sq_eq_soc y.1).mpr y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [e.finrank_eq, hsoc_fin1]
    change localHilbFn K A (IsLocalRing.maximalIdeal A) 1 + Module.finrank K _ = _ at hq
    unfold localHilbFn at hq
    omega
  have hhilb2 : localHilbFn K A (IsLocalRing.maximalIdeal A) 2 = 1 := by
    unfold localHilbFn
    have hq := Submodule.finrank_quotient_add_finrank
      (((IsLocalRing.maximalIdeal A ^ 3).restrictScalars K).comap
        ((IsLocalRing.maximalIdeal A ^ 2).restrictScalars K).subtype)
    have h2_fin : Module.finrank K ((IsLocalRing.maximalIdeal A ^ 2).restrictScalars K) = 1 := by
      rw [hmA_sq_eq_soc]; exact hsoc_fin1
    have h3_fin : Module.finrank K
        (((IsLocalRing.maximalIdeal A ^ 3).restrictScalars K).comap
          ((IsLocalRing.maximalIdeal A ^ 2).restrictScalars K).subtype) = 0 := by
      rw [hmA_cube_bot]
      have hbot : ((⊥ : Ideal A).restrictScalars K).comap
          ((IsLocalRing.maximalIdeal A ^ 2).restrictScalars K).subtype = ⊥ := by
        ext ⟨x, _⟩; simp
      rw [hbot, finrank_bot]
    change localHilbFn K A (IsLocalRing.maximalIdeal A) 2 + Module.finrank K _ = _ at hq
    unfold localHilbFn at hq
    omega
  exact ⟨hlocA, hfinA_eq, hsoc_fin1, hhilb0, hhilb1, hhilb2, hmA_cube_bot⟩

theorem cubic_step1_to_step4 [CharZero K] [IsAlgClosed K]
    {k m : ℕ} (hk : 2 ≤ k) (hm : k ^ 3 + 11 * k ^ 2 + 12 * k < m)
    (L : Fin k → Fin 2 → K) (hL : PairwiseNonProp L) :
    cactusRank (formF (m := m) 3 L) = k * (m + 2) ∧
    ∀ I : Ideal (MvPolynomial (VarIdx k m) K),
      IsMinimalApolar I (formF (m := m) 3 L) →
      (∀ v, InSupport I v ↔ ∃ r : Fin k, ∃ c : K, c ≠ 0 ∧ v = c • pointVec (L r)) ∧
      ∃ (comp : Fin k → Ideal (MvPolynomial (VarIdx k m) K))
        (Fcomp : Fin k → MvPolynomial (VarIdx k m) K),
        I = ⨅ r : Fin k, comp r ∧
        ∑ r : Fin k, Fcomp r = formF (m := m) 3 L ∧
        (∀ r : Fin k,
          Fcomp r ∈ MvPolynomial.homogeneousSubmodule (VarIdx k m) K 3 ∧
          IsApolar (comp r) (Fcomp r) ∧
          IsLocalSchemeAt (comp r) (pointVec (L r)) ∧
          schemeLen (comp r) = m + 2 ∧
          IsLocalGorenstein1m1 (comp r) (pointVec (L r)) m ∧
          (∀ x' : Fin 2 → K, hessianUMatrix (Fcomp r) x' =
            Matrix.diagonal (fun p : Fin k × Fin m =>
              if p.1 = r then 2 * (x' 0 * L r 0 + x' 1 * L r 1) else 0)) ∧
          (∀ ξ η ζ : Fin k × Fin m → K,
            apolarAct (linU ξ * linU η * linU ζ) (Fcomp r) = 0)) := by
  classical
  have hm1 : 1 ≤ m := by
    have : 0 < k ^ 3 + 11 * k ^ 2 + 12 * k := by positivity
    omega
  obtain ⟨x_gen, hx_gen⟩ := exists_generic_linP hL
  have hZ := proof_lem_2_1_natural_Z (K := K) (d := 3) (k := k) (m := m) le_rfl (by omega) hm1 L hL
  have hcr_le : cactusRank (formF (m := m) 3 L) ≤ k * (m + 2) := hZ.2.2.2.2.1
  have hcr_ge : k * (m + 2) ≤ cactusRank (formF (m := m) 3 L) := by
    apply le_csInf
    · exact ⟨k * (m + 2), naturalIdealZ L, hZ.2.1, hZ.2.2.2.1, hZ.2.2.1⟩
    · rintro L' ⟨I, hIzd, hIap, rfl⟩
      by_cases hle : schemeLen I ≤ k * (m + 2)
      · obtain ⟨D, _, hsum_le, _, _⟩ := exists_cubicDecomp_of_apolar hIzd hIap hle
        exact le_trans (cubic_step2_3_no_offline hk hm hL D hx_gen).1 hsum_le
      · omega
  have hcr_eq : cactusRank (formF (m := m) 3 L) = k * (m + 2) := le_antisymm hcr_le hcr_ge
  refine ⟨hcr_eq, fun I hImin => ?_⟩
  have hIlen : schemeLen I = k * (m + 2) := hImin.2.2.trans hcr_eq
  obtain ⟨D, _, hsum_le, _, hfull⟩ := exists_cubicDecomp_of_apolar hImin.1 hImin.2.1 (le_of_eq hIlen)
  have h23 := cubic_step2_3_no_offline hk hm hL D hx_gen
  have hsum_eq : ∑ q : D.idx, schemeLen (D.comp q) = k * (m + 2) := by omega
  obtain ⟨hI_eq_D, hsupp_D⟩ := hfull (hsum_eq.trans hIlen.symm)
  obtain ⟨q_of, c_of, hq_bij, hpt_of, hlen_rank, hVs_top, hVs_sum_km⟩ := h23.2 hsum_eq
  let eQ : Fin k ≃ D.idx := Equiv.ofBijective q_of hq_bij
  have hsum_Fcomp : ∑ r : Fin k, D.Fcomp (q_of r) = formF (m := m) 3 L :=
    (eQ.sum_comp D.Fcomp).trans D.Fcomp_sum
  let Vs : Fin k → Submodule K (Fin k × Fin m → K) := fun s =>
    LinearMap.range (hessianUMatrix (D.Fcomp (q_of s)) x_gen).mulVecLin
  let Us : Fin k → Submodule K (Fin k × Fin m → K) := fun s =>
    { carrier := {u | ∀ p : Fin k × Fin m, p.1 ≠ s → u p = 0}
      add_mem' := fun h1 h2 p hp => by simp [h1 p hp, h2 p hp]
      zero_mem' := fun p _ => rfl
      smul_mem' := fun c _ h p hp => by simp [h p hp] }
  have hVs_sum : ∑ s : Fin k, Module.finrank K (Vs s) = Fintype.card (Fin k × Fin m) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact hVs_sum_km
  have htarget : ∀ s : Fin k,
      (∀ ξ ∈ orthSub (Vs s), ∀ η₁ η₂ : Fin k × Fin m → K,
        apolarAct (linU ξ * linU η₁ * linU η₂) (D.Fcomp (q_of s)) = 0) ∧
      (∀ x' : Fin 2 → K, LinearMap.range (hessianUMatrix (D.Fcomp (q_of s)) x').mulVecLin ≤ Vs s) ∧
      (∀ x' : Fin 2 → K, x' 0 * L s 0 + x' 1 * L s 1 ≠ 0 →
        (hessianUMatrix (D.Fcomp (q_of s)) x').rank = Module.finrank K (Vs s)) := fun s =>
    cubic_target_socle_props D (q_of s) s (hpt_of s).1 (hpt_of s).2 (hx_gen s)
      (hlen_rank s).1 (hlen_rank s).2
  have hxs_step : ∀ s : Fin k,
      m ≤ Module.finrank K (Vs s) ∧
      (Module.finrank K (Vs s) = m →
        (∀ r : Fin k, Module.finrank K (Vs r) = m) →
        (⨆ r ∈ Finset.univ.erase s, Vs r) = (⨆ r ∈ Finset.univ.erase s, Us r)) := by
    intro s
    let xs : Fin 2 → K := ![L s 1, -L s 0]
    have hxs_self : xs 0 * L s 0 + xs 1 * L s 1 = 0 := by
      simp only [xs, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hxs_other : ∀ r : Fin k, r ≠ s → xs 0 * L r 0 + xs 1 * L r 1 ≠ 0 := by
      intro r hrs h0
      have hcross : L s 1 * L r 0 = L s 0 * L r 1 := by
        have h1 : L s 1 * L r 0 + -L s 0 * L r 1 = 0 := by
          simpa [xs, Matrix.cons_val_zero, Matrix.cons_val_one] using h0
        exact sub_eq_zero.mp (by rw [← h1]; ring)
      by_cases hLs0 : L s 0 ≠ 0
      · apply hL.2 r s hrs (L r 0 / L s 0)
        funext a; fin_cases a
        · simp [div_mul_cancel₀ _ hLs0]
        · simp only [Pi.smul_apply, smul_eq_mul, Fin.mk_one]
          rw [div_mul_eq_mul_div, mul_comm (L r 0), hcross, mul_comm (L s 0), mul_div_cancel_right₀ _ hLs0]
      · push Not at hLs0
        have hLs1 : L s 1 ≠ 0 := fun h1 => hL.1 s (by funext i; fin_cases i <;> assumption)
        rw [hLs0, zero_mul] at hcross
        have hLr0 : L r 0 = 0 := (mul_eq_zero.mp hcross).resolve_left hLs1
        apply hL.2 r s hrs (L r 1 / L s 1)
        funext a; fin_cases a
        · simp [hLs0, hLr0]
        · simp [div_mul_cancel₀ _ hLs1]
    have hsum_F_xs : ∑ r : Fin k, hessianUMatrix (D.Fcomp (q_of r)) xs =
        hessianUMatrix (formF (m := m) 3 L) xs := by
      rw [← hessianUMatrix_sum, hsum_Fcomp]
    have hblk := rank_sum_block_diag Vs hVs_top hVs_sum
      (fun r => hessianUMatrix (D.Fcomp (q_of r)) xs)
      (fun r => hessianUMatrix_isSymm _ _)
      (fun r => (htarget r).2.1 xs)
    rw [hsum_F_xs] at hblk
    have hdiag_xs := hessianUMatrix_formF3 (m := m) L xs
    have hrank_F_xs : (hessianUMatrix (formF (m := m) 3 L) xs).rank = (k - 1) * m := by
      rw [hdiag_xs, finrank_diagonal_range]
      have hfilt : Finset.univ.filter (fun p : Fin k × Fin m =>
          2 * (xs 0 * L p.1 0 + xs 1 * L p.1 1) ≠ 0) =
          (Finset.univ.erase s) ×ˢ (Finset.univ : Finset (Fin m)) := by
        ext ⟨r, i⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          Finset.mem_erase, and_true]
        by_cases hrs : r = s
        · subst hrs; simp [hxs_self]
        · simp [hrs, mul_ne_zero two_ne_zero (hxs_other r hrs)]
      rw [hfilt, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ s),
        Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_fin]
    have hother_rank : ∀ r ∈ Finset.univ.erase s,
        (hessianUMatrix (D.Fcomp (q_of r)) xs).rank = Module.finrank K (Vs r) := fun r hr =>
      (htarget r).2.2 xs (hxs_other r (Finset.ne_of_mem_erase hr))
    have hsplit_r := Finset.add_sum_erase Finset.univ
      (fun r => (hessianUMatrix (D.Fcomp (q_of r)) xs).rank) (Finset.mem_univ s)
    have hsplit_V := Finset.add_sum_erase Finset.univ
      (fun r => Module.finrank K (Vs r)) (Finset.mem_univ s)
    have hsum_erase_eq : ∑ r ∈ Finset.univ.erase s, (hessianUMatrix (D.Fcomp (q_of r)) xs).rank =
        ∑ r ∈ Finset.univ.erase s, Module.finrank K (Vs r) := Finset.sum_congr rfl hother_rank
    have hkm_split : k * m = m + (k - 1) * m := by
      have : k = 1 + (k - 1) := by omega
      calc k * m = (1 + (k - 1)) * m := congrArg (· * m) this
        _ = m + (k - 1) * m := by rw [Nat.add_mul, one_mul]
    have hsum_V_km : ∑ r : Fin k, Module.finrank K (Vs r) = k * m := hVs_sum_km
    have hge_m : m ≤ Module.finrank K (Vs s) := by omega
    refine ⟨hge_m, fun hms hall_m => ?_⟩
    have hrank_s0 : (hessianUMatrix (D.Fcomp (q_of s)) xs).rank = 0 := by omega
    have hMs_bot : LinearMap.range (hessianUMatrix (D.Fcomp (q_of s)) xs).mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp hrank_s0
    have himg_Vs : LinearMap.range (hessianUMatrix (formF (m := m) 3 L) xs).mulVecLin =
        ⨆ r ∈ Finset.univ.erase s, Vs r := by
      rw [hblk.1]
      apply le_antisymm
      · refine iSup_le fun r => ?_
        by_cases hrs : r = s
        · subst hrs; rw [hMs_bot]; exact bot_le
        · exact le_trans ((htarget r).2.1 xs)
            (le_iSup₂_of_le r (Finset.mem_erase.mpr ⟨hrs, Finset.mem_univ r⟩) le_rfl)
      · refine iSup₂_le fun r hr => ?_
        have hreq : LinearMap.range (hessianUMatrix (D.Fcomp (q_of r)) xs).mulVecLin = Vs r :=
          Submodule.eq_of_le_of_finrank_eq ((htarget r).2.1 xs) (hother_rank r hr)
        rw [← hreq]
        exact le_iSup (fun r => LinearMap.range (hessianUMatrix (D.Fcomp (q_of r)) xs).mulVecLin) r
    have himg_Us : LinearMap.range (hessianUMatrix (formF (m := m) 3 L) xs).mulVecLin =
        ⨆ r ∈ Finset.univ.erase s, Us r := by
      ext v
      have hmem_diag : v ∈ LinearMap.range (hessianUMatrix (formF (m := m) 3 L) xs).mulVecLin ↔
          ∀ p : Fin k × Fin m, 2 * (xs 0 * L p.1 0 + xs 1 * L p.1 1) = 0 → v p = 0 := by
        rw [hdiag_xs, ← SetLike.mem_coe, range_diagonal_mulVecLin]; rfl
      rw [hmem_diag]
      constructor
      · intro hv
        have hv_s : ∀ i : Fin m, v (s, i) = 0 := fun i => hv (s, i) (by simp [hxs_self])
        have hv_sum : v = ∑ r ∈ Finset.univ.erase s, (fun p : Fin k × Fin m => if p.1 = r then v p else 0) := by
          ext ⟨r, i⟩
          rw [Finset.sum_apply]
          by_cases hrs : r = s
          · subst hrs; rw [hv_s i]; symm
            refine Finset.sum_eq_zero fun r' hr' => by simp [(Finset.ne_of_mem_erase hr').symm]
          · rw [Finset.sum_eq_single r]
            · simp
            · intro r' _ hr'r; simp [Ne.symm hr'r]
            · intro h; exact (h (Finset.mem_erase.mpr ⟨hrs, Finset.mem_univ r⟩)).elim
        rw [hv_sum]
        refine Submodule.sum_mem _ fun r hr => Submodule.mem_iSup_of_mem r (Submodule.mem_iSup_of_mem hr ?_)
        intro p hp; simp [hp]
      · intro hv ⟨r, i⟩ hzero
        have hrs : r = s := by
          by_contra hne; exact mul_ne_zero two_ne_zero (hxs_other r hne) hzero
        subst hrs
        refine Submodule.iSup_induction' (p := fun r' => ⨆ (_ : r' ∈ Finset.univ.erase r), Us r')
          (motive := fun w _ => w (r, i) = 0)
          (fun r' z hz => Submodule.iSup_induction' (p := fun (_ : r' ∈ Finset.univ.erase r) => Us r')
            (motive := fun z _ => z (r, i) = 0)
            (fun hr' w hw => hw (r, i) (Finset.ne_of_mem_erase hr').symm)
            rfl (fun _ _ _ _ h1 h2 => by simp [h1, h2]) hz)
          rfl (fun _ _ _ _ h1 h2 => by simp [h1, h2]) hv
    exact himg_Vs.symm.trans himg_Us
  have hall_m : ∀ s : Fin k, Module.finrank K (Vs s) = m := by
    intro s
    by_contra hne
    have hgt : m < Module.finrank K (Vs s) := by have := (hxs_step s).1; omega
    have hlt : ∑ _r : Fin k, m < ∑ r : Fin k, Module.finrank K (Vs r) :=
      Finset.sum_lt_sum (fun r _ => (hxs_step r).1) ⟨s, Finset.mem_univ s, hgt⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
    have hsum_eq' : ∑ r : Fin k, Module.finrank K (Vs r) = k * m := hVs_sum_km
    omega
  have hall_len : ∀ s : Fin k, schemeLen (D.comp (q_of s)) = m + 2 := fun s => by
    have h1 := hlen_rank s; have h2 := hall_m s
    change (hessianUMatrix (D.Fcomp (q_of s)) x_gen).rank = m at h2
    omega
  have hVs_eq_Us : ∀ t : Fin k, Vs t = Us t := by
    intro t
    have hle : Vs t ≤ Us t := by
      intro v hv ⟨s, i⟩ hst
      have hmem_erase : v ∈ ⨆ r ∈ Finset.univ.erase s, Vs r :=
        Submodule.mem_iSup_of_mem t (Submodule.mem_iSup_of_mem
          (Finset.mem_erase.mpr ⟨hst.symm, Finset.mem_univ t⟩) hv)
      rw [(hxs_step s).2 (hall_m s) hall_m] at hmem_erase
      refine Submodule.iSup_induction' (p := fun r' => ⨆ (_ : r' ∈ Finset.univ.erase s), Us r')
        (motive := fun w _ => w (s, i) = 0)
        (fun r' z hz => Submodule.iSup_induction' (p := fun (_ : r' ∈ Finset.univ.erase s) => Us r')
          (motive := fun z _ => z (s, i) = 0)
          (fun hr' w hw => hw (s, i) (Finset.ne_of_mem_erase hr').symm)
          rfl (fun _ _ _ _ h1 h2 => by simp [h1, h2]) hz)
        rfl (fun _ _ _ _ h1 h2 => by simp [h1, h2]) hmem_erase
    have hUs_fin : Module.finrank K (Us t) = m := by
      let eU : Us t ≃ₗ[K] (Fin m → K) :=
        { toFun := fun u i => u.1 (t, i)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun w => ⟨fun p => if p.1 = t then w p.2 else 0, fun p hp => by simp [hp]⟩
          left_inv := fun ⟨u, hu⟩ => by
            apply Subtype.ext; funext ⟨r, i⟩
            by_cases hrt : r = t
            · subst hrt; simp
            · simp [hrt, hu (r, i) hrt]
          right_inv := fun w => by ext i; simp }
      rw [eU.finrank_eq, Module.finrank_pi, Fintype.card_fin]
    exact Submodule.eq_of_le_of_finrank_eq hle ((hall_m t).trans hUs_fin.symm)
  have hHess_exact : ∀ s : Fin k, ∀ x' : Fin 2 → K,
      hessianUMatrix (D.Fcomp (q_of s)) x' =
        Matrix.diagonal (fun p : Fin k × Fin m =>
          if p.1 = s then 2 * (x' 0 * L s 0 + x' 1 * L s 1) else 0) := by
    intro s x'
    ext p₁ p₂
    have hrange_other : ∀ r : Fin k, ∀ p : Fin k × Fin m, p.1 ≠ r →
        ∀ q' : Fin k × Fin m, hessianUMatrix (D.Fcomp (q_of r)) x' p q' = 0 := by
      intro r p hpr q'
      have hmem : (hessianUMatrix (D.Fcomp (q_of r)) x').mulVecLin (Pi.single q' 1) ∈ Us r :=
        hVs_eq_Us r ▸ (htarget r).2.1 x' ⟨Pi.single q' 1, rfl⟩
      have h0 := hmem p hpr
      simpa [Matrix.mulVec_single] using h0
    have hsym_other : ∀ r : Fin k, ∀ p q' : Fin k × Fin m, q'.1 ≠ r →
        hessianUMatrix (D.Fcomp (q_of r)) x' p q' = 0 := by
      intro r p q' hqr
      have hsym := hessianUMatrix_isSymm (D.Fcomp (q_of r)) x'
      have h1 : hessianUMatrix (D.Fcomp (q_of r)) x' p q' =
          hessianUMatrix (D.Fcomp (q_of r)) x' q' p := by
        simpa using (congrFun (congrFun hsym p) q').symm
      rw [h1]
      exact hrange_other r q' hqr p
    by_cases hp1s : p₁.1 = s
    · by_cases hp2s : p₂.1 = s
      · have hsum_F : ∑ r : Fin k, hessianUMatrix (D.Fcomp (q_of r)) x' p₁ p₂ =
            hessianUMatrix (formF (m := m) 3 L) x' p₁ p₂ := by
          have h1 : ∑ r : Fin k, hessianUMatrix (D.Fcomp (q_of r)) x' =
              hessianUMatrix (formF (m := m) 3 L) x' := by
            rw [← hessianUMatrix_sum, hsum_Fcomp]
          rw [← Matrix.sum_apply, h1]
        rw [Finset.sum_eq_single s (fun r _ hrs => hrange_other r p₁ (hp1s.symm ▸ hrs.symm) p₂)
          (fun h => (h (Finset.mem_univ s)).elim)] at hsum_F
        rw [hsum_F, hessianUMatrix_formF3, Matrix.diagonal_apply, Matrix.diagonal_apply]
        by_cases hp12 : p₁ = p₂
        · subst hp12; simp [hp1s]
        · simp [hp12]
      · rw [hsym_other s p₁ p₂ hp2s, Matrix.diagonal_apply]
        by_cases hp12 : p₁ = p₂
        · subst hp12; exact absurd hp1s hp2s
        · simp [hp12]
    · rw [hrange_other s p₁ hp1s p₂, Matrix.diagonal_apply]
      by_cases hp12 : p₁ = p₂
      · subst hp12; simp [hp1s]
      · simp [hp12]
  have hPi03_zero : ∀ s : Fin k, ∀ ξ η ζ : Fin k × Fin m → K,
      apolarAct (linU ξ * linU η * linU ζ) (D.Fcomp (q_of s)) = 0 := by
    intro s ξ η ζ
    let ξs : Fin k × Fin m → K := fun p => if p.1 = s then ξ p else 0
    let ξo : Fin k × Fin m → K := fun p => if p.1 = s then 0 else ξ p
    have hξ_eq : ξ = ξs + ξo := by ext p; by_cases hp : p.1 = s <;> simp [ξs, ξo, hp]
    have hξo_orth : ξo ∈ orthSub (Vs s) := by
      rw [hVs_eq_Us s, mem_orthSub]
      intro u hu
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases hp : p.1 = s
      · simp [ξo, hp]
      · simp [hu p hp]
    have h0_o : apolarAct (linU ξo * linU η * linU ζ) (D.Fcomp (q_of s)) = 0 :=
      (htarget s).1 ξo hξo_orth η ζ
    have h0_s : apolarAct (linU ξs * linU η * linU ζ) (D.Fcomp (q_of s)) = 0 := by
      have hsum0 : ∑ r : Fin k, apolarAct (linU ξs * linU η * linU ζ) (D.Fcomp (q_of r)) = 0 := by
        rw [← apolarAct_sum_right, hsum_Fcomp]
        exact apolarAct_linU_linU_linU_formF3 L ξs η ζ
      rw [Finset.sum_eq_single s] at hsum0
      · exact hsum0
      · intro r _ hrs
        have hξs_orth : ξs ∈ orthSub (Vs r) := by
          rw [hVs_eq_Us r, mem_orthSub]
          intro u hu
          refine Finset.sum_eq_zero fun p _ => ?_
          by_cases hp : p.1 = s
          · simp [hu p (hp.symm ▸ hrs.symm)]
          · simp [ξs, hp]
        exact (htarget r).1 ξs hξs_orth η ζ
      · intro h; exact (h (Finset.mem_univ s)).elim
    rw [hξ_eq, linU_add, add_mul, add_mul, apolarAct_add_left, h0_s, h0_o, add_zero]
  refine ⟨fun v => ?_, fun r => D.comp (q_of r), fun r => D.Fcomp (q_of r), ?_, ?_, fun r => ?_⟩
  · rw [hsupp_D]
    constructor
    · rintro ⟨q, c, hc, rfl⟩
      obtain ⟨r, rfl⟩ := hq_bij.2 q
      exact ⟨r, c * c_of r, mul_ne_zero hc (hpt_of r).1, by rw [(hpt_of r).2, mul_smul]⟩
    · rintro ⟨r, c, hc, rfl⟩
      exact ⟨q_of r, c * (c_of r)⁻¹, mul_ne_zero hc (inv_ne_zero (hpt_of r).1),
        by rw [(hpt_of r).2, mul_smul, inv_smul_smul₀ (hpt_of r).1]⟩
  · rw [hI_eq_D]
    apply le_antisymm
    · exact le_iInf fun r => iInf_le D.comp (q_of r)
    · refine le_iInf fun q => ?_
      obtain ⟨r, rfl⟩ := hq_bij.2 q
      exact iInf_le (fun s => D.comp (q_of s)) r
  · exact hsum_Fcomp
  · have hloc_r : IsLocalSchemeAt (D.comp (q_of r)) (pointVec (L r)) :=
      isLocalSchemeAt_smul (hpt_of r).1 ((hpt_of r).2 ▸ D.comp_local (q_of r))
    have hF3_r : (D.Fcomp (q_of r)).IsHomogeneous 3 :=
      (MvPolynomial.mem_homogeneousSubmodule 3 _).mp (D.Fcomp_homog (q_of r))
    exact ⟨D.Fcomp_homog (q_of r), D.Fcomp_apolar (q_of r), hloc_r, hall_len r,
      cubic_step4_local_gorenstein hm1 r (D.comp (q_of r)) (D.Fcomp (q_of r))
        hloc_r (hall_len r) hF3_r (D.Fcomp_apolar (q_of r)) (hHess_exact r) (hPi03_zero r),
      hHess_exact r, hPi03_zero r⟩

/-! ### Part 7: Step 5 — Strict Uniqueness at `(d, k) = (3, 2)` -/

lemma step5_local_data [CharZero K] [IsAlgClosed K]
    {m : ℕ} (hm1 : 1 ≤ m) {L : Fin 2 → Fin 2 → K}
    (s : Fin 2) (comp_s : Ideal (MvPolynomial (VarIdx 2 m) K))
    (F_s : MvPolynomial (VarIdx 2 m) K)
    (NP : Fin 2 → Fin 2 → K)
    (hN_eval : ∀ a b : Fin 2, MvPolynomial.eval (pointVec (k := 2) (m := m) (L b)) (linP (NP a)) = if a = b then 1 else 0)
    (hF3 : F_s.IsHomogeneous 3) (hFap : IsApolar comp_s F_s)
    (hloc_s : IsLocalSchemeAt comp_s (pointVec (L s)))
    (hlen_s : schemeLen comp_s = m + 2)
    (hGor_s : IsLocalGorenstein1m1 comp_s (pointVec (L s)) m)
    (hHess_s : ∀ x' : Fin 2 → K, hessianUMatrix F_s x' =
      Matrix.diagonal (fun p : Fin 2 × Fin m =>
        if p.1 = s then 2 * (x' 0 * L s 0 + x' 1 * L s 1) else 0)) :
    let J := comp_s ⊔ Ideal.span ({linP (NP s) - 1} : Set (MvPolynomial (VarIdx 2 m) K))
    let A := MvPolynomial (VarIdx 2 m) K ⧸ J
    ∃ (hlocA : IsLocalRing A),
      let _ := hlocA
      let mA := IsLocalRing.maximalIdeal A
      (∀ f, Ideal.Quotient.mk J f ∈ mA ↔ MvPolynomial.eval (pointVec (L s)) f = 0) ∧
      mA ^ 3 = ⊥ ∧
      ∃ Λ : A →ₗ[K] K,
        (∀ a ≤ 3, ∀ h : MvPolynomial (VarIdx 2 m) K, h.IsHomogeneous a →
          Λ (Ideal.Quotient.mk J h) =
            MvPolynomial.constantCoeff (apolarAct (linP (NP s) ^ (3 - a) * h) F_s)) ∧
        (∀ z ∈ mA ^ 2, Λ z = 0 → z = 0) ∧
        (∀ z ∈ mA ^ 2, ∀ b ∈ mA, z * b = 0) ∧
        (∀ ξ : Fin 2 × Fin m → K, (∀ i : Fin m, ξ (s, i) = 0) →
          Ideal.Quotient.mk J (linU ξ) ∈ mA ^ 2) ∧
        (∃ ξ_s : Fin m → K, ∃ z_s ∈ mA ^ 2,
          Ideal.Quotient.mk J (linP (NP (1 - s))) =
            Ideal.Quotient.mk J (linU (fun p => if p.1 = s then ξ_s p.2 else 0)) + z_s) := by
  intro J A
  have hNs_hom : (linP (k := 2) (m := m) (NP s)).IsHomogeneous 1 := linP_isHomogeneous (NP s)
  have hNs_ev : MvPolynomial.eval (pointVec (k := 2) (m := m) (L s)) (linP (k := 2) (m := m) (NP s)) = 1 := by
    simp [hN_eval s s]
  have hnzd := localScheme_nzd hloc_s hNs_hom hNs_ev
  obtain ⟨hlocA, hfinA, hmA_iff, hmA_fin, _⟩ := localScheme_isLocalRing hloc_s hNs_hom hNs_ev
  have hfinA_eq : Module.finrank K A = m + 2 := hfinA.trans hlen_s
  have _ : FiniteDimensional K A := Module.finite_of_finrank_pos (by omega)
  have hGor := hGor_s (linP (NP s)) ((MvPolynomial.mem_homogeneousSubmodule 1 _).mpr hNs_hom) hNs_ev
  obtain ⟨hlocA', _, _, _, _, hhilb2', hcube'⟩ := hGor
  have hloc_eq : hlocA' = hlocA := Subsingleton.elim _ _
  subst hloc_eq
  let _ := hlocA'
  obtain ⟨Λ, hΛ⟩ := exists_local_duality_functional hloc_s.1 hNs_hom hnzd hF3 hFap
  let mA := IsLocalRing.maximalIdeal A
  have hpair_U : ∀ ξ η : Fin 2 × Fin m → K,
      Λ (Ideal.Quotient.mk J (linU ξ) * Ideal.Quotient.mk J (linU η)) =
        2 * ∑ i : Fin m, ξ (s, i) * η (s, i) := by
    intro ξ η
    have h2 : (linU ξ * linU η).IsHomogeneous 2 := (linU_isHomogeneous ξ).mul (linU_isHomogeneous η)
    have hΛ2 := hΛ 2 (by norm_num) _ h2
    simp only [Nat.reduceSub, pow_one] at hΛ2
    rw [← map_mul, hΛ2, ← mul_assoc, ← hessianUMatrix_mulVec_dotProduct, hHess_s (NP s)]
    have hNP_ev : NP s 0 * L s 0 + NP s 1 * L s 1 = 1 := by
      have := hNs_ev; rw [eval_linP] at this; simpa [pointVec] using this
    simp only [dotProduct, Matrix.mulVec_diagonal, hNP_ev, mul_one, Finset.mul_sum]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
    · refine Finset.sum_congr rfl fun i _ => by simp; ring
    · intro r _ hrs; refine Finset.sum_eq_zero fun i _ => by simp [hrs]
    · intro h; exact (h (Finset.mem_univ s)).elim
  have hmA2_fin1 : Module.finrank K ((mA ^ 2).restrictScalars K) = 1 := by
    unfold localHilbFn at hhilb2'
    have hq := Submodule.finrank_quotient_add_finrank
      (((mA ^ 3).restrictScalars K).comap ((mA ^ 2).restrictScalars K).subtype)
    have h3_0 : Module.finrank K
        (((mA ^ 3).restrictScalars K).comap ((mA ^ 2).restrictScalars K).subtype) = 0 := by
      rw [hcube']
      have hbot : ((⊥ : Ideal A).restrictScalars K).comap ((mA ^ 2).restrictScalars K).subtype = ⊥ := by
        ext ⟨x, _⟩; simp
      rw [hbot, finrank_bot]
    change Module.finrank K _ = 1 at hhilb2'
    rw [h3_0, add_zero] at hq
    exact hq.symm.trans hhilb2'
  have hmA2_soc : ∀ z ∈ mA ^ 2, ∀ b ∈ mA, z * b = 0 := by
    intro z hz b hb
    have hmem : z * b ∈ mA ^ 3 := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ]
      exact Ideal.mul_mem_mul hz hb
    rw [hcube'] at hmem
    exact hmem
  have hΛ_inj_mA2 : ∀ z ∈ mA ^ 2, Λ z = 0 → z = 0 := by
    let i0 : Fin m := ⟨0, hm1⟩
    let e0 : A := Ideal.Quotient.mk J (linU (Pi.single (s, i0) 1)) *
        Ideal.Quotient.mk J (linU (Pi.single (s, i0) 1))
    have he0_mem : e0 ∈ (mA ^ 2).restrictScalars K := by
      rw [sq]
      have hm0 : Ideal.Quotient.mk J (linU (Pi.single (s, i0) 1)) ∈ mA :=
        (hmA_iff _).mpr (by simp [eval_linU, pointVec])
      exact Ideal.mul_mem_mul hm0 hm0
    have he0_Λ : Λ e0 = 2 := by
      rw [hpair_U]
      rw [Finset.sum_eq_single i0
        (fun i _ hi => by simp [Pi.single_eq_of_ne (show (s, i) ≠ (s, i0) from fun h => hi (Prod.mk.inj h).2)])
        (fun h => (h (Finset.mem_univ i0)).elim)]
      simp
    have he0_ne : e0 ≠ 0 := fun h0 => by rw [h0, map_zero] at he0_Λ; exact two_ne_zero he0_Λ.symm
    have hspan_eq : Submodule.span K ({e0} : Set A) = (mA ^ 2).restrictScalars K := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_singleton_le_iff_mem]; exact he0_mem
      · rw [finrank_span_singleton he0_ne, hmA2_fin1]
    intro z hz hΛz
    have hz_span : z ∈ Submodule.span K ({e0} : Set A) := hspan_eq.symm ▸ hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz_span
    rw [map_smul, smul_eq_mul, he0_Λ] at hΛz
    have hc0 : c = 0 := (mul_eq_zero.mp hΛz).resolve_right two_ne_zero
    rw [hc0, zero_smul]
  let mAsub : Submodule K A := mA.restrictScalars K
  let Ts : (Fin m → K) →ₗ[K] mAsub :=
    { toFun := fun v =>
        ⟨Ideal.Quotient.mk J (linU (fun p => if p.1 = s then v p.2 else 0)),
          (hmA_iff _).mpr (by simp [eval_linU, pointVec])⟩
      map_add' := fun v1 v2 => by
        apply Subtype.ext
        have hfun : (fun p : Fin 2 × Fin m => if p.1 = s then (v1 + v2) p.2 else 0) =
            (fun p => if p.1 = s then v1 p.2 else 0) + (fun p => if p.1 = s then v2 p.2 else 0) := by
          ext p; by_cases hp : p.1 = s <;> simp [hp]
        change Ideal.Quotient.mk J (linU _) = _
        rw [hfun, linU_add, map_add]; rfl
      map_smul' := fun c v => by
        apply Subtype.ext
        have hfun : (fun p : Fin 2 × Fin m => if p.1 = s then (c • v) p.2 else 0) =
            c • (fun p => if p.1 = s then v p.2 else 0) := by
          ext p; by_cases hp : p.1 = s <;> simp [hp]
        change Ideal.Quotient.mk J (linU _) = c • _
        rw [hfun, linU_smul, ← MvPolynomial.smul_eq_C_mul]
        exact map_smul (Ideal.Quotient.mkₐ K J) c _ }
  have hTs_inj : Function.Injective Ts := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    funext i
    have h0 : Λ ((Ts v).1 * Ideal.Quotient.mk J (linU (Pi.single (s, i) 1))) = 0 := by
      rw [congrArg Subtype.val hv]; simp
    have h1 := hpair_U (fun p => if p.1 = s then v p.2 else 0) (Pi.single (s, i) 1)
    change Λ ((Ts v).1 * Ideal.Quotient.mk J (linU (Pi.single (s, i) 1))) = _ at h1
    rw [h0] at h1
    rw [Finset.sum_eq_single i
      (fun j _ hj => by simp [Pi.single_eq_of_ne (show (s, j) ≠ (s, i) from fun h => hj (Prod.mk.inj h).2)])
      (fun h => (h (Finset.mem_univ i)).elim)] at h1
    simp only [↓reduceIte, Pi.single_eq_same, mul_one] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left two_ne_zero
  let mA2_in : Submodule K mAsub := ((mA ^ 2).restrictScalars K).comap mAsub.subtype
  have hmA2_in_fin : Module.finrank K mA2_in = 1 := by
    have e : mA2_in ≃ₗ[K] (mA ^ 2).restrictScalars K :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨⟨y.1, Ideal.pow_le_self (by norm_num) y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [e.finrank_eq, hmA2_fin1]
  have hdisj : LinearMap.range Ts ⊓ mA2_in = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro a ⟨⟨v, rfl⟩, h2⟩
    have hv0 : v = 0 := by
      funext i
      have hmul0 : (Ts v).1 * Ideal.Quotient.mk J (linU (Pi.single (s, i) 1)) = 0 :=
        hmA2_soc (Ts v).1 h2 _ ((hmA_iff _).mpr (by simp [eval_linU, pointVec]))
      have h0 := hpair_U (fun p => if p.1 = s then v p.2 else 0) (Pi.single (s, i) 1)
      change Λ ((Ts v).1 * Ideal.Quotient.mk J (linU (Pi.single (s, i) 1))) = _ at h0
      rw [hmul0, map_zero] at h0
      rw [Finset.sum_eq_single i
        (fun j _ hj => by simp [Pi.single_eq_of_ne (show (s, j) ≠ (s, i) from fun h => hj (Prod.mk.inj h).2)])
        (fun h => (h (Finset.mem_univ i)).elim)] at h0
      simp only [↓reduceIte, Pi.single_eq_same, mul_one] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_left two_ne_zero
    rw [hv0, map_zero]
  have hsup_top : LinearMap.range Ts ⊔ mA2_in = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range Ts) mA2_in
    have hTs_fin : Module.finrank K (LinearMap.range Ts) = m := by
      rw [← (LinearEquiv.ofInjective Ts hTs_inj).finrank_eq, Module.finrank_pi, Fintype.card_fin]
    have hmAsub_fin : Module.finrank K mAsub = m + 1 := by
      change Module.finrank K mAsub + 1 = schemeLen comp_s at hmA_fin; omega
    rw [hdisj, finrank_bot, add_zero, hTs_fin, hmA2_in_fin] at hadd
    omega
  have horth_mA2 : ∀ ξ : Fin 2 × Fin m → K, (∀ i : Fin m, ξ (s, i) = 0) →
      Ideal.Quotient.mk J (linU ξ) ∈ mA ^ 2 := by
    intro ξ hξ0
    have hmem : (⟨Ideal.Quotient.mk J (linU ξ), (hmA_iff _).mpr (by simp [eval_linU, pointVec])⟩ : mAsub) ∈
        LinearMap.range Ts ⊔ mA2_in := hsup_top ▸ Submodule.mem_top
    obtain ⟨_, ⟨v, hv⟩, z, hz, heq⟩ := Submodule.mem_sup.mp hmem
    have hval : Ideal.Quotient.mk J (linU ξ) = (Ts v).1 + z.1 :=
      (congrArg Subtype.val heq).symm.trans (by rw [hv]; rfl)
    have hv0 : v = 0 := by
      funext i
      have h1 := hpair_U ξ (Pi.single (s, i) 1)
      have hsum0 : ∑ j : Fin m, ξ (s, j) * (Pi.single (s, i) (1 : K) : Fin 2 × Fin m → K) (s, j) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [hξ0 j]
      rw [hsum0, mul_zero, hval, add_mul, map_add] at h1
      have hz0 : z.1 * Ideal.Quotient.mk J (linU (Pi.single (s, i) 1)) = 0 :=
        hmA2_soc z.1 hz _ ((hmA_iff _).mpr (by simp [eval_linU, pointVec]))
      rw [hz0, map_zero, add_zero] at h1
      have h2 := hpair_U (fun p => if p.1 = s then v p.2 else 0) (Pi.single (s, i) 1)
      change Λ ((Ts v).1 * Ideal.Quotient.mk J (linU (Pi.single (s, i) 1))) = _ at h2
      rw [h2] at h1
      rw [Finset.sum_eq_single i
        (fun j _ hj => by simp [Pi.single_eq_of_ne (show (s, j) ≠ (s, i) from fun h => hj (Prod.mk.inj h).2)])
        (fun h => (h (Finset.mem_univ i)).elim)] at h1
      simp only [↓reduceIte, Pi.single_eq_same, mul_one] at h1
      exact (mul_eq_zero.mp h1).resolve_left two_ne_zero
    rw [hval, hv0, map_zero]
    have hz' : z.1 ∈ mA ^ 2 := hz
    simpa using hz'
  have hN_other_mA : Ideal.Quotient.mk J (linP (NP (1 - s))) ∈ mA :=
    (hmA_iff _).mpr (by rw [hN_eval (1 - s) s]; fin_cases s <;> simp)
  have hN_mem : (⟨Ideal.Quotient.mk J (linP (NP (1 - s))), hN_other_mA⟩ : mAsub) ∈
      LinearMap.range Ts ⊔ mA2_in := hsup_top ▸ Submodule.mem_top
  obtain ⟨_, ⟨ξ_s, hξs⟩, z_s, hzs, hNeq⟩ := Submodule.mem_sup.mp hN_mem
  have hN_val : Ideal.Quotient.mk J (linP (NP (1 - s))) = (Ts ξ_s).1 + z_s.1 :=
    (congrArg Subtype.val hNeq).symm.trans (by rw [hξs]; rfl)
  exact ⟨hlocA', hmA_iff, hcube', Λ, hΛ, hΛ_inj_mA2, hmA2_soc, horth_mA2, ξ_s, z_s.1, hzs, hN_val⟩

/-- Per-component generator check for Step 5: once `mk (dualMu (L s)) = 0` and `Λ_s (mk (linU η)) = 0`
in `A_s`, we have `naturalIdealZr (L s) s = comp s`. -/
lemma step5_comp_eq_Zr [CharZero K] [IsAlgClosed K]
    {m : ℕ} {L : Fin 2 → Fin 2 → K}
    (s : Fin 2) (comp_s : Ideal (MvPolynomial (VarIdx 2 m) K))
    (F_s : MvPolynomial (VarIdx 2 m) K)
    (Ns : MvPolynomial (VarIdx 2 m) K) (hNs_hom : Ns.IsHomogeneous 1)
    (hnzd : ∀ h, Ns * h ∈ comp_s → h ∈ comp_s)
    (hloc_s : IsLocalSchemeAt comp_s (pointVec (L s)))
    (hlen_s : schemeLen comp_s = m + 2)
    (hZ_s : IsLocalSchemeAt (naturalIdealZr (m := m) (L s) s) (pointVec (k := 2) (m := m) (L s)) ∧
      schemeLen (naturalIdealZr (m := m) (L s) s) = m + 2)
    (hlocA : IsLocalRing (MvPolynomial (VarIdx 2 m) K ⧸ (comp_s ⊔ Ideal.span ({Ns - 1} : Set _))))
    (hmA_iff : ∀ f, Ideal.Quotient.mk (comp_s ⊔ Ideal.span ({Ns - 1} : Set _)) f ∈
      @IsLocalRing.maximalIdeal _ _ hlocA ↔ MvPolynomial.eval (pointVec (L s)) f = 0)
    (hcube : (@IsLocalRing.maximalIdeal _ _ hlocA) ^ 3 = ⊥)
    (Λ : (MvPolynomial (VarIdx 2 m) K ⧸ (comp_s ⊔ Ideal.span ({Ns - 1} : Set _))) →ₗ[K] K)
    (hΛ : ∀ a ≤ 3, ∀ h : MvPolynomial (VarIdx 2 m) K, h.IsHomogeneous a →
      Λ (Ideal.Quotient.mk _ h) = MvPolynomial.constantCoeff (apolarAct (Ns ^ (3 - a) * h) F_s))
    (hΛ_inj : ∀ z ∈ (@IsLocalRing.maximalIdeal _ _ hlocA) ^ 2, Λ z = 0 → z = 0)
    (horth : ∀ ξ : Fin 2 × Fin m → K, (∀ i : Fin m, ξ (s, i) = 0) →
      Ideal.Quotient.mk (comp_s ⊔ Ideal.span ({Ns - 1} : Set _)) (linU ξ) ∈
        (@IsLocalRing.maximalIdeal _ _ hlocA) ^ 2)
    (hpair : ∀ ξ η : Fin 2 × Fin m → K,
      MvPolynomial.constantCoeff (apolarAct (Ns * linU ξ * linU η) F_s) =
        2 * ∑ i : Fin m, ξ (s, i) * η (s, i))
    (hmu_zero : Ideal.Quotient.mk (comp_s ⊔ Ideal.span ({Ns - 1} : Set _)) (dualMu (L s)) = 0)
    (hΛ_U : ∀ η : Fin 2 × Fin m → K, Λ (Ideal.Quotient.mk _ (linU η)) = 0) :
    naturalIdealZr (L s) s = comp_s := by
  let J := comp_s ⊔ Ideal.span ({Ns - 1} : Set (MvPolynomial (VarIdx 2 m) K))
  let _ := hlocA
  have hlift : ∀ {d : ℕ} {g : MvPolynomial (VarIdx 2 m) K},
      g.IsHomogeneous d → Ideal.Quotient.mk J g = 0 → g ∈ comp_s := fun hg h0 =>
    mem_ideal_of_mem_sup_span_sub_one hloc_s.1.1 hNs_hom hnzd hg
      (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hle : naturalIdealZr (L s) s ≤ comp_s := by
    unfold naturalIdealZr
    rw [Ideal.span_le]
    intro f hf
    rcases hf with (((hmu | hother) | hprod) | hdiff) | hcube_gen
    · rw [Set.mem_singleton_iff] at hmu; subst hmu
      have hmu_hom : (dualMu (k := 2) (m := m) (L s)).IsHomogeneous 1 := by
        unfold dualMu
        exact ((MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X _ _)).sub
          ((MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X _ _))
      exact hlift hmu_hom hmu_zero
    · rcases hother with ⟨t, j, hts, rfl⟩
      apply hlift (MvPolynomial.isHomogeneous_X K _)
      rw [← linU_single (t, j)]
      have horth_f : ∀ i : Fin m, (Pi.single (t, j) (1 : K) : Fin 2 × Fin m → K) (s, i) = 0 := fun i => by
        have hne : (s, i) ≠ (t, j) := fun h => hts (congrArg Prod.fst h).symm
        simp [hne]
      exact hΛ_inj _ (horth _ horth_f) (hΛ_U _)
    · rcases hprod with ⟨i, j, hij, rfl⟩
      have h2 : (MvPolynomial.X (Sum.inr (s, i)) * MvPolynomial.X (Sum.inr (s, j)) :
          MvPolynomial (VarIdx 2 m) K).IsHomogeneous 2 :=
        (MvPolynomial.isHomogeneous_X K _).mul (MvPolynomial.isHomogeneous_X K _)
      apply hlift h2
      rw [← linU_single (s, i), ← linU_single (s, j)]
      apply hΛ_inj
      · rw [map_mul, sq]
        exact Ideal.mul_mem_mul ((hmA_iff _).mpr (by simp [eval_linU, pointVec]))
          ((hmA_iff _).mpr (by simp [eval_linU, pointVec]))
      · have h2u : (linU (Pi.single (s, i) (1 : K)) * linU (Pi.single (s, j) 1)).IsHomogeneous 2 :=
          (linU_isHomogeneous _).mul (linU_isHomogeneous _)
        have hL := hΛ 2 (by norm_num) _ h2u
        simp only [Nat.reduceSub, pow_one] at hL
        rw [hL, ← mul_assoc, hpair]
        have h0 : ∑ a : Fin m, (Pi.single (s, i) (1 : K) : Fin 2 × Fin m → K) (s, a) *
            (Pi.single (s, j) (1 : K) : Fin 2 × Fin m → K) (s, a) = 0 :=
          Finset.sum_eq_zero fun a _ => by
            by_cases hai : a = i
            · subst hai; simp [Pi.single_eq_of_ne (show (s, a) ≠ (s, j) from fun h => hij (Prod.mk.inj h).2)]
            · simp [Pi.single_eq_of_ne (show (s, a) ≠ (s, i) from fun h => hai (Prod.mk.inj h).2)]
        rw [h0, mul_zero]
    · rcases hdiff with ⟨i, j, rfl⟩
      have h2i' : (MvPolynomial.X (Sum.inr (s, i)) ^ 2 : MvPolynomial (VarIdx 2 m) K).IsHomogeneous 2 := by
        simpa using (MvPolynomial.isHomogeneous_X K (Sum.inr (s, i))).pow 2
      have h2j' : (MvPolynomial.X (Sum.inr (s, j)) ^ 2 : MvPolynomial (VarIdx 2 m) K).IsHomogeneous 2 := by
        simpa using (MvPolynomial.isHomogeneous_X K (Sum.inr (s, j))).pow 2
      apply hlift (h2i'.sub h2j')
      apply hΛ_inj
      · rw [map_sub, map_pow, map_pow, sq, sq, sq]
        have hx_mA : ∀ a : Fin m, Ideal.Quotient.mk J (MvPolynomial.X (Sum.inr (s, a))) ∈
            IsLocalRing.maximalIdeal (MvPolynomial (VarIdx 2 m) K ⧸ J) := fun a =>
          (hmA_iff _).mpr (by simp [pointVec])
        exact Submodule.sub_mem _
          (Ideal.mul_mem_mul (hx_mA i) (hx_mA i))
          (Ideal.mul_mem_mul (hx_mA j) (hx_mA j))
      · rw [map_sub, map_sub, sq, sq, ← linU_single (s, i), ← linU_single (s, j)]
        have h2i : (linU (Pi.single (s, i) (1 : K)) * linU (Pi.single (s, i) 1)).IsHomogeneous 2 :=
          (linU_isHomogeneous _).mul (linU_isHomogeneous _)
        have h2j : (linU (Pi.single (s, j) (1 : K)) * linU (Pi.single (s, j) 1)).IsHomogeneous 2 :=
          (linU_isHomogeneous _).mul (linU_isHomogeneous _)
        have hLi := hΛ 2 (by norm_num) _ h2i
        have hLj := hΛ 2 (by norm_num) _ h2j
        simp only [Nat.reduceSub, pow_one] at hLi hLj
        rw [hLi, hLj, ← mul_assoc, ← mul_assoc, hpair, hpair]
        have hsi : ∑ a : Fin m, (Pi.single (s, i) (1 : K) : Fin 2 × Fin m → K) (s, a) *
            (Pi.single (s, i) (1 : K) : Fin 2 × Fin m → K) (s, a) = 1 := by
          rw [Finset.sum_eq_single i
            (fun a _ ha => by simp [Pi.single_eq_of_ne (show (s, a) ≠ (s, i) from fun h => ha (Prod.mk.inj h).2)])
            (fun h => (h (Finset.mem_univ i)).elim)]; simp
        have hsj : ∑ a : Fin m, (Pi.single (s, j) (1 : K) : Fin 2 × Fin m → K) (s, a) *
            (Pi.single (s, j) (1 : K) : Fin 2 × Fin m → K) (s, a) = 1 := by
          rw [Finset.sum_eq_single j
            (fun a _ ha => by simp [Pi.single_eq_of_ne (show (s, a) ≠ (s, j) from fun h => ha (Prod.mk.inj h).2)])
            (fun h => (h (Finset.mem_univ j)).elim)]; simp
        rw [hsi, hsj, sub_self]
    · rcases hcube_gen with ⟨i, rfl⟩
      have h3 : (MvPolynomial.X (Sum.inr (s, i)) ^ 3 : MvPolynomial (VarIdx 2 m) K).IsHomogeneous 3 := by
        simpa using (MvPolynomial.isHomogeneous_X K (Sum.inr (s, i))).pow 3
      apply hlift h3
      have hmem : Ideal.Quotient.mk J (MvPolynomial.X (Sum.inr (s, i)) ^ 3) ∈
          IsLocalRing.maximalIdeal (MvPolynomial (VarIdx 2 m) K ⧸ J) ^ 3 := by
        rw [map_pow]
        exact Ideal.pow_mem_pow ((hmA_iff _).mpr (by simp [pointVec])) 3
      rw [hcube] at hmem
      exact hmem
  exact eq_of_le_of_schemeLen_eq hZ_s.1.1 hloc_s.1 hle (hZ_s.2.trans hlen_s.symm)

theorem cubic_step5_unique_3_2 [CharZero K] [IsAlgClosed K]
    {m : ℕ} (hm : 2 ^ 3 + 11 * 2 ^ 2 + 12 * 2 < m)
    (L : Fin 2 → Fin 2 → K) (hL : PairwiseNonProp L)
    (I : Ideal (MvPolynomial (VarIdx 2 m) K)) (hI : IsMinimalApolar I (formF (m := m) 3 L)) :
    I = naturalIdealZ (m := m) L := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨_, hcls⟩ := cubic_step1_to_step4 (k := 2) (m := m) le_rfl hm L hL
  obtain ⟨_, comp, Fcomp, hI_eq, hFsum, hcomp_props⟩ := hcls I hI
  have hZ := proof_lem_2_1_natural_Z (K := K) (d := 3) (k := 2) (m := m) le_rfl (by omega) hm1 L hL
  let Δ : K := L 0 0 * L 1 1 - L 0 1 * L 1 0
  have hΔ_ne : Δ ≠ 0 := by
    intro h0
    have hcross : L 0 0 * L 1 1 = L 0 1 * L 1 0 := sub_eq_zero.mp h0
    by_cases hL10 : L 1 0 ≠ 0
    · apply hL.2 0 1 (by decide) (L 0 0 / L 1 0)
      funext a; fin_cases a
      · simp [div_mul_cancel₀ _ hL10]
      · simp only [Pi.smul_apply, smul_eq_mul, Fin.mk_one]
        rw [div_mul_eq_mul_div, hcross, mul_div_cancel_right₀ _ hL10]
    · push Not at hL10
      have hL11 : L 1 1 ≠ 0 := fun h1 => hL.1 1 (by funext i; fin_cases i <;> assumption)
      rw [hL10, mul_zero] at hcross
      have hL00 : L 0 0 = 0 := (mul_eq_zero.mp hcross).resolve_right hL11
      apply hL.2 0 1 (by decide) (L 0 1 / L 1 1)
      funext a; fin_cases a
      · simp [hL00, hL10]
      · simp [div_mul_cancel₀ _ hL11]
  let NP : Fin 2 → (Fin 2 → K) := fun s =>
    if s = 0 then ![L 1 1 / Δ, -L 1 0 / Δ] else ![-L 0 1 / Δ, L 0 0 / Δ]
  let N : Fin 2 → MvPolynomial (VarIdx 2 m) K := fun s => linP (NP s)
  have hN_hom : ∀ s : Fin 2, (N s).IsHomogeneous 1 := fun s => linP_isHomogeneous (NP s)
  have hN_eval : ∀ s t : Fin 2, MvPolynomial.eval (pointVec (k := 2) (m := m) (L t)) (N s) = if s = t then 1 else 0 := by
    intro s t
    fin_cases s <;> fin_cases t <;>
      simp only [N, NP, eval_linP, pointVec, Sum.elim_inl, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
    · field_simp [hΔ_ne]; dsimp only [Δ]; ring
    · field_simp [hΔ_ne]; ring
    · field_simp [hΔ_ne]; ring
    · field_simp [hΔ_ne]; dsimp only [Δ]; ring
  have hN_dualMu : ∀ s : Fin 2, N (1 - s) = MvPolynomial.C (if s = 0 then -Δ⁻¹ else Δ⁻¹) * dualMu (L s) := by
    intro s
    fin_cases s
    · simp only [Fin.zero_eta, sub_zero, ↓reduceIte, N, NP, linP, dualMu, Fin.reduceEq,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mul_sub, ← mul_assoc, ← map_mul, ← mul_assoc, ← map_mul,
        show -Δ⁻¹ * L 0 1 = -L 0 1 / Δ by ring,
        show -Δ⁻¹ * L 0 0 = -(L 0 0 / Δ) by ring, map_neg, neg_mul, sub_neg_eq_add]
    · simp only [Fin.mk_one, sub_self, ↓reduceIte, N, NP, linP, dualMu, Fin.reduceEq,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mul_sub, ← mul_assoc, ← map_mul, ← mul_assoc, ← map_mul,
        show Δ⁻¹ * L 1 1 = L 1 1 / Δ by ring,
        show Δ⁻¹ * L 1 0 = L 1 0 / Δ by ring,
        show -L 1 0 / Δ = -(L 1 0 / Δ) by ring, map_neg, neg_mul, sub_eq_add_neg]
  let Jof : Fin 2 → Ideal (MvPolynomial (VarIdx 2 m) K) := fun s =>
    comp s ⊔ Ideal.span ({N s - 1} : Set (MvPolynomial (VarIdx 2 m) K))
  have hnzd_of : ∀ s : Fin 2, ∀ h, N s * h ∈ comp s → h ∈ comp s := fun s =>
    localScheme_nzd (hcomp_props s).2.2.1 (hN_hom s) (by simp [hN_eval s s])
  obtain ⟨hloc0, hmA0_iff, hcube0, Λ0, hΛ0, hΛ0_inj, hmA02_soc, horth0, ξ0, z0, hz0_mem, hN1_eq⟩ :=
    step5_local_data hm1 0 (comp 0) (Fcomp 0) NP hN_eval
      ((MvPolynomial.mem_homogeneousSubmodule 3 _).mp (hcomp_props 0).1) (hcomp_props 0).2.1
      (hcomp_props 0).2.2.1 (hcomp_props 0).2.2.2.1 (hcomp_props 0).2.2.2.2.1 (hcomp_props 0).2.2.2.2.2.1
  obtain ⟨hloc1, hmA1_iff, hcube1, Λ1, hΛ1, hΛ1_inj, hmA12_soc, horth1, ξ1, z1, hz1_mem, hN0_eq⟩ :=
    step5_local_data hm1 1 (comp 1) (Fcomp 1) NP hN_eval
      ((MvPolynomial.mem_homogeneousSubmodule 3 _).mp (hcomp_props 1).1) (hcomp_props 1).2.1
      (hcomp_props 1).2.2.1 (hcomp_props 1).2.2.2.1 (hcomp_props 1).2.2.2.2.1 (hcomp_props 1).2.2.2.2.2.1
  have hact_P_quad : ∀ (x : Fin 2 → K) (r : Fin 2),
      apolarAct (linP (k := 2) (m := m) x) (quadBlock r) = 0 := by
    intro x r; unfold linP
    rw [apolarAct_add_left, ← MvPolynomial.smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul,
      apolarAct_smul_left, apolarAct_smul_left, apolarAct_X_inl_quadBlock, apolarAct_X_inl_quadBlock]
    simp
  have hact_PP_F3 : ∀ (x₁ x₂ : Fin 2 → K),
      apolarAct (linP (k := 2) (m := m) x₁ * linP x₂) (formF (m := m) 3 L) = 0 := by
    intro x₁ x₂
    unfold formF
    rw [apolarAct_sum_right]
    refine Finset.sum_eq_zero fun r _ => ?_
    simp only [Nat.reduceSub, pow_one]
    have hlin : apolarAct (linP (k := 2) (m := m) x₂) (linForm (L r)) =
        MvPolynomial.C (x₂ 0 * L r 0 + x₂ 1 * L r 1) := by
      simpa [linP] using apolarAct_linP_linForm (k := 2) (m := m) x₂ (L r)
    rw [apolarAct_mul, apolarAct_linear_mul (linP_isHomogeneous x₂), hact_P_quad, mul_zero, add_zero,
      hlin, ← MvPolynomial.smul_eq_C_mul, apolarAct_smul_right, hact_P_quad, smul_zero]
  have hF01_sum : Fcomp 0 + Fcomp 1 = formF (m := m) 3 L := by
    simpa [Fin.sum_univ_two] using hFsum
  have hpair_01 : ∀ (s : Fin 2) (ξ η : Fin 2 × Fin m → K),
      MvPolynomial.constantCoeff (apolarAct (N s * linU ξ * linU η) (Fcomp s)) =
        2 * ∑ i : Fin m, ξ (s, i) * η (s, i) := by
    intro s ξ η
    rw [← hessianUMatrix_mulVec_dotProduct, (hcomp_props s).2.2.2.2.2.1 (NP s)]
    have hNP_ev : NP s 0 * L s 0 + NP s 1 * L s 1 = 1 := by
      have := hN_eval s s; simp only [↓reduceIte, N, eval_linP, pointVec, Sum.elim_inl] at this; exact this
    simp only [dotProduct, Matrix.mulVec_diagonal, hNP_ev, mul_one, Finset.mul_sum]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
    · refine Finset.sum_congr rfl fun i _ => by simp; ring
    · intro r _ hrs; refine Finset.sum_eq_zero fun i _ => by simp [hrs]
    · intro h; exact (h (Finset.mem_univ s)).elim
  have hξ0_zero : ξ0 = 0 := by
    funext i
    let η : Fin 2 × Fin m → K := Pi.single (0, i) 1
    have hsum0 : MvPolynomial.constantCoeff (apolarAct (N 0 * N 1 * linU η) (Fcomp 0)) +
        MvPolynomial.constantCoeff (apolarAct (N 0 * N 1 * linU η) (Fcomp 1)) = 0 := by
      rw [← map_add, ← apolarAct_add_right, hF01_sum, mul_comm (N 0 * N 1), apolarAct_mul,
        hact_PP_F3 (NP 0) (NP 1), apolarAct_zero_right, map_zero]
    have ht0 : MvPolynomial.constantCoeff (apolarAct (N 0 * N 1 * linU η) (Fcomp 0)) = 2 * ξ0 i := by
      have h2 : (N 1 * linU η).IsHomogeneous 2 := (hN_hom 1).mul (linU_isHomogeneous η)
      have hL := hΛ0 2 (by norm_num) _ h2
      simp only [Nat.reduceSub, pow_one] at hL
      rw [mul_assoc, ← hL, map_mul (Ideal.Quotient.mk (Jof 0))]
      change Λ0 (Ideal.Quotient.mk (Jof 0) (N (1 - 0)) * Ideal.Quotient.mk (Jof 0) (linU η)) = 2 * ξ0 i
      rw [hN1_eq, add_mul, map_add]
      have hz0' : z0 * Ideal.Quotient.mk (Jof 0) (linU η) = 0 :=
        hmA02_soc z0 hz0_mem _ ((hmA0_iff _).mpr (by simp [eval_linU, pointVec]))
      rw [hz0', map_zero, add_zero, ← map_mul]
      have h2' : (linU (fun p => if p.1 = 0 then ξ0 p.2 else 0) * linU η).IsHomogeneous 2 :=
        (linU_isHomogeneous _).mul (linU_isHomogeneous η)
      have hL' := hΛ0 2 (by norm_num) _ h2'
      simp only [Nat.reduceSub, pow_one] at hL'
      rw [hL', ← mul_assoc, hpair_01 0]
      rw [Finset.sum_eq_single i
        (fun j _ hj => by
          have hne : ((0 : Fin 2), j) ≠ (0, i) := fun h => hj (Prod.mk.inj h).2
          simp [η, Pi.single_eq_of_ne hne])
        (fun h => (h (Finset.mem_univ i)).elim)]
      simp [η]
    have ht1 : MvPolynomial.constantCoeff (apolarAct (N 0 * N 1 * linU η) (Fcomp 1)) = 0 := by
      have h2 : (N 0 * linU η).IsHomogeneous 2 := (hN_hom 0).mul (linU_isHomogeneous η)
      have hL := hΛ1 2 (by norm_num) _ h2
      simp only [Nat.reduceSub, pow_one] at hL
      rw [show N 0 * N 1 * linU η = N 1 * (N 0 * linU η) by ring, ← hL, map_mul (Ideal.Quotient.mk (Jof 1))]
      change Λ1 (Ideal.Quotient.mk (Jof 1) (N (1 - 1)) * Ideal.Quotient.mk (Jof 1) (linU η)) = 0
      rw [hN0_eq, add_mul, map_add]
      have hz1' : z1 * Ideal.Quotient.mk (Jof 1) (linU η) = 0 :=
        hmA12_soc z1 hz1_mem _ ((hmA1_iff _).mpr (by simp [eval_linU, pointVec]))
      rw [hz1', map_zero, add_zero, ← map_mul]
      have h2' : (linU (fun p => if p.1 = 1 then ξ1 p.2 else 0) * linU η).IsHomogeneous 2 :=
        (linU_isHomogeneous _).mul (linU_isHomogeneous η)
      have hL' := hΛ1 2 (by norm_num) _ h2'
      simp only [Nat.reduceSub, pow_one] at hL'
      rw [hL', ← mul_assoc, hpair_01 1]
      have h0 : ∑ j : Fin m, (if (1 : Fin 2) = 1 then ξ1 j else 0) * η (1, j) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [η]
      rw [h0, mul_zero]
    rw [ht0, ht1, add_zero] at hsum0
    exact (mul_eq_zero.mp hsum0).resolve_left two_ne_zero
  have hξ1_zero : ξ1 = 0 := by
    funext i
    let η : Fin 2 × Fin m → K := Pi.single (1, i) 1
    have hsum0 : MvPolynomial.constantCoeff (apolarAct (N 0 * N 1 * linU η) (Fcomp 0)) +
        MvPolynomial.constantCoeff (apolarAct (N 0 * N 1 * linU η) (Fcomp 1)) = 0 := by
      rw [← map_add, ← apolarAct_add_right, hF01_sum, mul_comm (N 0 * N 1), apolarAct_mul,
        hact_PP_F3 (NP 0) (NP 1), apolarAct_zero_right, map_zero]
    have ht0 : MvPolynomial.constantCoeff (apolarAct (N 0 * N 1 * linU η) (Fcomp 0)) = 0 := by
      have h2 : (N 1 * linU η).IsHomogeneous 2 := (hN_hom 1).mul (linU_isHomogeneous η)
      have hL := hΛ0 2 (by norm_num) _ h2
      simp only [Nat.reduceSub, pow_one] at hL
      rw [mul_assoc, ← hL, map_mul (Ideal.Quotient.mk (Jof 0))]
      change Λ0 (Ideal.Quotient.mk (Jof 0) (N (1 - 0)) * Ideal.Quotient.mk (Jof 0) (linU η)) = 0
      rw [hN1_eq, hξ0_zero]
      have h0lin : linU (K := K) (fun p : Fin 2 × Fin m => if p.1 = 0 then (0 : Fin m → K) p.2 else 0) = 0 := by
        unfold linU; simp
      rw [h0lin, map_zero, zero_add]
      rw [hmA02_soc z0 hz0_mem _ ((hmA0_iff _).mpr (by simp [eval_linU, pointVec])), map_zero]
    have ht1 : MvPolynomial.constantCoeff (apolarAct (N 0 * N 1 * linU η) (Fcomp 1)) = 2 * ξ1 i := by
      have h2 : (N 0 * linU η).IsHomogeneous 2 := (hN_hom 0).mul (linU_isHomogeneous η)
      have hL := hΛ1 2 (by norm_num) _ h2
      simp only [Nat.reduceSub, pow_one] at hL
      rw [show N 0 * N 1 * linU η = N 1 * (N 0 * linU η) by ring, ← hL, map_mul (Ideal.Quotient.mk (Jof 1))]
      change Λ1 (Ideal.Quotient.mk (Jof 1) (N (1 - 1)) * Ideal.Quotient.mk (Jof 1) (linU η)) = 2 * ξ1 i
      rw [hN0_eq, add_mul, map_add]
      have hz1' : z1 * Ideal.Quotient.mk (Jof 1) (linU η) = 0 :=
        hmA12_soc z1 hz1_mem _ ((hmA1_iff _).mpr (by simp [eval_linU, pointVec]))
      rw [hz1', map_zero, add_zero, ← map_mul]
      have h2' : (linU (fun p => if p.1 = 1 then ξ1 p.2 else 0) * linU η).IsHomogeneous 2 :=
        (linU_isHomogeneous _).mul (linU_isHomogeneous η)
      have hL' := hΛ1 2 (by norm_num) _ h2'
      simp only [Nat.reduceSub, pow_one] at hL'
      rw [hL', ← mul_assoc, hpair_01 1]
      rw [Finset.sum_eq_single i
        (fun j _ hj => by
          have hne : ((1 : Fin 2), j) ≠ (1, i) := fun h => hj (Prod.mk.inj h).2
          simp [η, Pi.single_eq_of_ne hne])
        (fun h => (h (Finset.mem_univ i)).elim)]
      simp [η]
    rw [ht0, ht1, zero_add] at hsum0
    exact (mul_eq_zero.mp hsum0).resolve_left two_ne_zero
  have hN1_z0 : Ideal.Quotient.mk (Jof 0) (N 1) = z0 := by
    have h0lin : linU (K := K) (fun p : Fin 2 × Fin m => if p.1 = 0 then ξ0 p.2 else 0) = 0 := by
      rw [hξ0_zero]; unfold linU; simp
    simpa [h0lin] using hN1_eq
  have hN0_z1 : Ideal.Quotient.mk (Jof 1) (N 0) = z1 := by
    have h0lin : linU (K := K) (fun p : Fin 2 × Fin m => if p.1 = 1 then ξ1 p.2 else 0) = 0 := by
      rw [hξ1_zero]; unfold linU; simp
    simpa [h0lin] using hN0_eq
  have hz0_eq0 : z0 = 0 := by
    apply hΛ0_inj z0 hz0_mem
    have hsum0 : MvPolynomial.constantCoeff (apolarAct (N 0 ^ 2 * N 1) (Fcomp 0)) +
        MvPolynomial.constantCoeff (apolarAct (N 0 ^ 2 * N 1) (Fcomp 1)) = 0 := by
      rw [← map_add, ← apolarAct_add_right, hF01_sum, show N 0 ^ 2 * N 1 = N 0 * (N 0 * N 1) by ring,
        apolarAct_mul, hact_PP_F3 (NP 0) (NP 1), apolarAct_zero_right, map_zero]
    have ht0 : MvPolynomial.constantCoeff (apolarAct (N 0 ^ 2 * N 1) (Fcomp 0)) = Λ0 z0 := by
      have hL := hΛ0 1 (by norm_num) (N 1) (hN_hom 1)
      simp only [Nat.reduceSub] at hL
      rw [← hL, hN1_z0]
    have ht1 : MvPolynomial.constantCoeff (apolarAct (N 0 ^ 2 * N 1) (Fcomp 1)) = 0 := by
      have h2 : (N 0 ^ 2).IsHomogeneous 2 := by simpa using (hN_hom 0).pow 2
      have hL := hΛ1 2 (by norm_num) (N 0 ^ 2) h2
      simp only [Nat.reduceSub, pow_one] at hL
      rw [mul_comm (N 0 ^ 2), ← hL, map_pow (Ideal.Quotient.mk (Jof 1)), hN0_z1, sq,
        hmA12_soc z1 hz1_mem z1 (Ideal.pow_le_self (by norm_num) hz1_mem), map_zero]
    rw [ht0, ht1, add_zero] at hsum0
    exact hsum0
  have hz1_eq0 : z1 = 0 := by
    apply hΛ1_inj z1 hz1_mem
    have hsum0 : MvPolynomial.constantCoeff (apolarAct (N 1 ^ 2 * N 0) (Fcomp 0)) +
        MvPolynomial.constantCoeff (apolarAct (N 1 ^ 2 * N 0) (Fcomp 1)) = 0 := by
      rw [← map_add, ← apolarAct_add_right, hF01_sum, show N 1 ^ 2 * N 0 = N 1 * (N 1 * N 0) by ring,
        apolarAct_mul, hact_PP_F3 (NP 1) (NP 0), apolarAct_zero_right, map_zero]
    have ht1 : MvPolynomial.constantCoeff (apolarAct (N 1 ^ 2 * N 0) (Fcomp 1)) = Λ1 z1 := by
      have hL := hΛ1 1 (by norm_num) (N 0) (hN_hom 0)
      simp only [Nat.reduceSub] at hL
      rw [← hL, hN0_z1]
    have ht0 : MvPolynomial.constantCoeff (apolarAct (N 1 ^ 2 * N 0) (Fcomp 0)) = 0 := by
      have h2 : (N 1 ^ 2).IsHomogeneous 2 := by simpa using (hN_hom 1).pow 2
      have hL := hΛ0 2 (by norm_num) (N 1 ^ 2) h2
      simp only [Nat.reduceSub, pow_one] at hL
      rw [mul_comm (N 1 ^ 2), ← hL, map_pow (Ideal.Quotient.mk (Jof 0)), hN1_z0, hz0_eq0,
        zero_pow two_ne_zero, map_zero]
    rw [ht0, ht1, zero_add] at hsum0
    exact hsum0
  have hΛ0_U : ∀ η : Fin 2 × Fin m → K, Λ0 (Ideal.Quotient.mk (Jof 0) (linU η)) = 0 := by
    intro η
    have hsum0 : MvPolynomial.constantCoeff (apolarAct (N 0 ^ 2 * linU η) (Fcomp 0)) +
        MvPolynomial.constantCoeff (apolarAct (N 0 ^ 2 * linU η) (Fcomp 1)) = 0 := by
      rw [← map_add, ← apolarAct_add_right, hF01_sum, mul_comm (N 0 ^ 2), apolarAct_mul, sq,
        hact_PP_F3 (NP 0) (NP 0), apolarAct_zero_right, map_zero]
    have ht0 : MvPolynomial.constantCoeff (apolarAct (N 0 ^ 2 * linU η) (Fcomp 0)) =
        Λ0 (Ideal.Quotient.mk (Jof 0) (linU η)) := by
      have hL := hΛ0 1 (by norm_num) (linU η) (linU_isHomogeneous η)
      simp only [Nat.reduceSub] at hL
      exact hL.symm
    have ht1 : MvPolynomial.constantCoeff (apolarAct (N 0 ^ 2 * linU η) (Fcomp 1)) = 0 := by
      have h2 : (N 0 ^ 2).IsHomogeneous 2 := by simpa using (hN_hom 0).pow 2
      have h3 : (N 0 ^ 2 * linU η).IsHomogeneous 3 := h2.mul (linU_isHomogeneous η)
      have hL := hΛ1 3 le_rfl _ h3
      simp only [Nat.sub_self, pow_zero, one_mul] at hL
      rw [← hL, map_mul (Ideal.Quotient.mk (Jof 1)), map_pow (Ideal.Quotient.mk (Jof 1)),
        hN0_z1, hz1_eq0, zero_pow two_ne_zero, zero_mul, map_zero]
    rw [ht0, ht1, add_zero] at hsum0
    exact hsum0
  have hΛ1_U : ∀ η : Fin 2 × Fin m → K, Λ1 (Ideal.Quotient.mk (Jof 1) (linU η)) = 0 := by
    intro η
    have hsum0 : MvPolynomial.constantCoeff (apolarAct (N 1 ^ 2 * linU η) (Fcomp 0)) +
        MvPolynomial.constantCoeff (apolarAct (N 1 ^ 2 * linU η) (Fcomp 1)) = 0 := by
      rw [← map_add, ← apolarAct_add_right, hF01_sum, mul_comm (N 1 ^ 2), apolarAct_mul, sq,
        hact_PP_F3 (NP 1) (NP 1), apolarAct_zero_right, map_zero]
    have ht1 : MvPolynomial.constantCoeff (apolarAct (N 1 ^ 2 * linU η) (Fcomp 1)) =
        Λ1 (Ideal.Quotient.mk (Jof 1) (linU η)) := by
      have hL := hΛ1 1 (by norm_num) (linU η) (linU_isHomogeneous η)
      simp only [Nat.reduceSub] at hL
      exact hL.symm
    have ht0 : MvPolynomial.constantCoeff (apolarAct (N 1 ^ 2 * linU η) (Fcomp 0)) = 0 := by
      have h2 : (N 1 ^ 2).IsHomogeneous 2 := by simpa using (hN_hom 1).pow 2
      have h3 : (N 1 ^ 2 * linU η).IsHomogeneous 3 := h2.mul (linU_isHomogeneous η)
      have hL := hΛ0 3 le_rfl _ h3
      simp only [Nat.sub_self, pow_zero, one_mul] at hL
      rw [← hL, map_mul (Ideal.Quotient.mk (Jof 0)), map_pow (Ideal.Quotient.mk (Jof 0)),
        hN1_z0, hz0_eq0, zero_pow two_ne_zero, zero_mul, map_zero]
    rw [ht0, ht1, zero_add] at hsum0
    exact hsum0
  have hmu0_zero : Ideal.Quotient.mk (Jof 0) (dualMu (L 0)) = 0 := by
    have hN_zero : Ideal.Quotient.mk (Jof 0) (N (1 - 0)) = 0 := by simpa [hz0_eq0] using hN1_z0
    rw [hN_dualMu 0, ← MvPolynomial.smul_eq_C_mul] at hN_zero
    have hsm : Ideal.Quotient.mk (Jof 0) ((if (0 : Fin 2) = 0 then -Δ⁻¹ else Δ⁻¹) • dualMu (L 0)) =
        (if (0 : Fin 2) = 0 then -Δ⁻¹ else Δ⁻¹) • Ideal.Quotient.mk (Jof 0) (dualMu (L 0)) :=
      map_smul (Ideal.Quotient.mkₐ K (Jof 0)) _ _
    rw [hsm] at hN_zero
    exact (smul_eq_zero.mp hN_zero).resolve_left (by simp [hΔ_ne])
  have hmu1_zero : Ideal.Quotient.mk (Jof 1) (dualMu (L 1)) = 0 := by
    have hN_zero : Ideal.Quotient.mk (Jof 1) (N (1 - 1)) = 0 := by simpa [hz1_eq0] using hN0_z1
    rw [hN_dualMu 1, ← MvPolynomial.smul_eq_C_mul] at hN_zero
    have hsm : Ideal.Quotient.mk (Jof 1) ((if (1 : Fin 2) = 0 then -Δ⁻¹ else Δ⁻¹) • dualMu (L 1)) =
        (if (1 : Fin 2) = 0 then -Δ⁻¹ else Δ⁻¹) • Ideal.Quotient.mk (Jof 1) (dualMu (L 1)) :=
      map_smul (Ideal.Quotient.mkₐ K (Jof 1)) _ _
    rw [hsm] at hN_zero
    exact (smul_eq_zero.mp hN_zero).resolve_left (by simp [hΔ_ne])
  have heq0 : naturalIdealZr (L 0) 0 = comp 0 :=
    step5_comp_eq_Zr 0 (comp 0) (Fcomp 0) (N 0) (hN_hom 0) (hnzd_of 0)
      (hcomp_props 0).2.2.1 (hcomp_props 0).2.2.2.1 ⟨(hZ.1 0).1, (hZ.1 0).2.1⟩
      hloc0 hmA0_iff hcube0 Λ0 hΛ0 hΛ0_inj horth0 (hpair_01 0) hmu0_zero hΛ0_U
  have heq1 : naturalIdealZr (L 1) 1 = comp 1 :=
    step5_comp_eq_Zr 1 (comp 1) (Fcomp 1) (N 1) (hN_hom 1) (hnzd_of 1)
      (hcomp_props 1).2.2.1 (hcomp_props 1).2.2.2.1 ⟨(hZ.1 1).1, (hZ.1 1).2.1⟩
      hloc1 hmA1_iff hcube1 Λ1 hΛ1 hΛ1_inj horth1 (hpair_01 1) hmu1_zero hΛ1_U
  rw [hI_eq]
  unfold naturalIdealZ
  congr 1
  funext s
  fin_cases s
  · exact heq0.symm
  · exact heq1.symm

end MainTheoremHelpers

/-! ### Part 8: Theorem 1.1 (`proof_thm_1_1_main`) -/

/-- Theorem 1.1: Complete negative resolution, exact cactus rank, local Gorenstein `(1, m, 1)`
classification, universal regularity obstruction, uniqueness at `(3, 2)`, and moduli family. -/
theorem proof_thm_1_1_main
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
        ∀ w : syzygySpace (m := m) d L, IsMinimalApolar (Φ w) (formF (m := m) d L)) := by
  have hm1 : 1 ≤ m := by
    have : 0 < k ^ 3 + 11 * k ^ 2 + 12 * k := by positivity
    omega
  obtain ⟨hcr3, hcls3⟩ := cubic_step1_to_step4 hk hm L hL
  have h3_for_prop23 :
      cactusRank (formF (m := m) 3 L) = k * (m + 2) ∧
      ∀ I : Ideal (MvPolynomial (VarIdx k m) K),
        IsMinimalApolar I (formF (m := m) 3 L) →
        (∀ v, InSupport I v ↔ ∃ r : Fin k, ∃ c : K, c ≠ 0 ∧ v = c • pointVec (L r)) ∧
        ∃ comp : Fin k → Ideal (MvPolynomial (VarIdx k m) K),
          I = ⨅ r : Fin k, comp r ∧
          ∀ r : Fin k,
            IsLocalSchemeAt (comp r) (pointVec (L r)) ∧
            schemeLen (comp r) = m + 2 ∧
            IsLocalGorenstein1m1 (comp r) (pointVec (L r)) m := by
    refine ⟨hcr3, fun I hI => ?_⟩
    obtain ⟨hsupp, comp, _, hIeq, _, hprops⟩ := hcls3 I hI
    exact ⟨hsupp, comp, hIeq, fun r => ⟨(hprops r).2.2.1, (hprops r).2.2.2.1, (hprops r).2.2.2.2.1⟩⟩
  have hZ := proof_lem_2_1_natural_Z (K := K) (d := d) (k := k) (m := m) hd (by omega) hm1 L hL
  have h123 :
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
        schemeReg (naturalIdealZ (m := m) L) = max 2 (k - 1)) := by
    by_cases hd3 : d = 3
    · subst hd3
      refine ⟨hcr3, fun I hI => ?_,
        ⟨⟨hZ.2.1, hZ.2.2.2.1, hZ.2.2.1.trans hcr3.symm⟩, hZ.2.2.2.2.2.2.2.2⟩⟩
      obtain ⟨hsupp, comp, _, hIeq, _, hprops⟩ := hcls3 I hI
      have hS : ∀ r : Fin k, InSupport I (pointVec (L r)) := fun r =>
        (hsupp _).mpr ⟨r, 1, one_ne_zero, by simp⟩
      have h22 := proof_lem_2_2_subscheme (by omega) L hL I hI.1 hS
      exact ⟨hsupp, ⟨comp, hIeq, fun r => ⟨(hprops r).2.2.1, (hprops r).2.2.2.1, (hprops r).2.2.2.2.1⟩⟩,
        h22.1, h22.2, fun hdk => by omega⟩
    · have hd4 : 4 ≤ d := by omega
      obtain ⟨hcrd, hclsd, hZd⟩ := proof_prop_2_3_reduction hd4 hk hm1 L hL h3_for_prop23
      refine ⟨hcrd, fun I hI => ?_, hZd⟩
      obtain ⟨hsupp, hcomp, hh1, hreg⟩ := hclsd I hI
      exact ⟨hsupp, hcomp, hh1, hreg, fun hdk => by omega⟩
  refine ⟨h123.1, h123.2.1, h123.2.2, ?_, ?_⟩
  · intro hd3 hk2 I hI
    subst hd3; subst hk2
    exact cubic_step5_unique_3_2 hm L hL I hI
  · intro hdk
    obtain ⟨hdim, Φ, hΦinj, hΦprops⟩ := proof_thm_1_1_moduli_family hd hdk hm1 L hL
    refine ⟨hdim, Φ, hΦinj, fun w => ?_⟩
    obtain ⟨hzd, hap, hlen⟩ := hΦprops w
    exact ⟨hzd, hap, hlen.trans h123.1.symm⟩

end Apolar071

end
