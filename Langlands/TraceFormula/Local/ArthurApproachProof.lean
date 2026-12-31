import Langlands.TraceFormula.Local.ArthurApproachStatement

/-! # Proof of the approach to the identity off the root walls

A one-parameter subgroup `x ↦ (x ^ μ i)_i` of the split torus with `⟨χ_α, μ⟩ ≠ 0` for every
nonzero restricted root `α` meets the root walls only at the finitely many `x` with
`x ^ (2⟨χ_α, μ⟩) = 1`. Since a nonarchimedean local field has no isolated points, the
identity is a limit of the remaining `x`, and its image is a limit of points off the walls. -/

noncomputable section

set_option autoImplicit false

open Classical
open Filter Topology Polynomial

namespace Langlands.TraceFormula.Local

open GMFamily Stabilization.Local.Weighted
open Endoscopy.Weighted.LogGerm (Torus eval)

universe u w

/-- A nonarchimedean local field has no isolated points. -/
theorem localField_nhdsNE_neBot {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (x : F) : (𝓝[≠] x).NeBot := by
  have h0 : (𝓝[≠] (0 : F)).NeBot := by
    by_contra h
    rw [Filter.not_neBot, ← isOpen_singleton_iff_punctured_nhds] at h
    obtain ⟨γ, hγ, hsub⟩ :=
      (IsValuativeTopology.hasBasis_nhds_zero' F).mem_iff.mp (h.mem_nhds rfl)
    obtain ⟨δ, hδ0, hδ1⟩ := ValuativeRel.IsNontrivial.exists_lt_one (R := F)
    obtain ⟨s, rfl⟩ := ValuativeRel.valuation_surjective γ
    obtain ⟨r, rfl⟩ := ValuativeRel.valuation_surjective δ
    have hmem : r * s ∈ {y : F | ValuativeRel.valuation F y < ValuativeRel.valuation F s} := by
      show ValuativeRel.valuation F (r * s) < ValuativeRel.valuation F s
      rw [map_mul]
      exact mul_lt_of_lt_one_left (zero_lt_iff.mpr hγ) hδ1
    have hrs : r * s = 0 := hsub hmem
    rcases mul_eq_zero.mp hrs with hr | hs
    · exact hδ0.ne' (by simp [hr])
    · exact hγ (by simp [hs])
  have hmap := (Homeomorph.addLeft x).map_punctured_nhds_eq 0
  simp only [Homeomorph.coe_addLeft, add_zero] at hmap
  rw [← hmap]
  exact h0.map _

/-- Finitely many nonzero integral characters of `ℤ^T` have a common direction `μ ∈ ℤ^T` on
which none of them vanishes. The direction `μ i = s ^ (e i)` comes from an integer `s` that is
not a root of the product of the polynomials `∑ i, c α i X ^ (e i)`. -/
theorem exists_integral_direction {T : Type} [Fintype T] {ι : Type*} (S : Finset ι)
    (c : ι → T → ℤ) (hc : ∀ α ∈ S, c α ≠ 0) :
    ∃ μ : T → ℤ, ∀ α ∈ S, ∑ i, c α i * μ i ≠ 0 := by
  let e := Fintype.equivFin T
  let p : ι → ℤ[X] := fun α => ∑ i, C (c α i) * X ^ (e i : ℕ)
  have hcoeff : ∀ α j, (p α).coeff (e j : ℕ) = c α j := by
    intro α j
    simp only [p, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      rw [ite_eq_right_iff]
      intro h
      exact absurd (e.injective (Fin.ext h)).symm hij
    · simp
  have hp : ∀ α ∈ S, p α ≠ 0 := by
    intro α hα h
    apply hc α hα
    funext j
    have := hcoeff α j
    rw [h, coeff_zero] at this
    exact this.symm
  have hP : (∏ α ∈ S, p α) ≠ 0 := Finset.prod_ne_zero_iff.mpr hp
  obtain ⟨s, hs⟩ : ∃ s : ℤ, (∏ α ∈ S, p α).eval s ≠ 0 := by
    by_contra h
    push Not at h
    apply hP
    apply eq_zero_of_infinite_isRoot
    have : {x | IsRoot (∏ α ∈ S, p α) x} = Set.univ := Set.eq_univ_of_forall fun x => h x
    rw [this]
    exact Set.infinite_univ
  refine ⟨fun i => s ^ (e i : ℕ), fun α hα => ?_⟩
  rw [eval_prod, Finset.prod_ne_zero_iff] at hs
  have := hs α hα
  simpa [p, eval_finsetSum] using this

theorem arthurApproach : ArthurApproachStatement := by
  intro F _ _ _ _ E _ _ _ R a T _ χ hχ
  have : ∀ x : F, (𝓝[≠] x).NeBot := localField_nhdsNE_neBot
  set S := (restrictedRoots a R).erase 0 with hS
  obtain ⟨μ, hμ⟩ := exists_integral_direction S χ hχ
  set k : a → ℤ := fun α => ∑ i, χ α i * μ i with hk
  let ψ : Fˣ → Torus F T := fun x i => x ^ μ i
  have hψ : Continuous ψ := continuous_pi fun i => continuous_zpow (μ i)
  have hψ1 : ψ 1 = 1 := by funext i; simp [ψ]
  have hzsum : ∀ (x : Fˣ) (s : Finset T) (f : T → ℤ), ∏ i ∈ s, x ^ f i = x ^ ∑ i ∈ s, f i := by
    intro x s f
    induction s using Finset.cons_induction with
    | empty => simp
    | cons j s hj ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add]
  have heval : ∀ (x : Fˣ) (α : a), eval (χ α) (ψ x) = x ^ k α := by
    intro x α
    simp only [Endoscopy.Weighted.LogGerm.eval, ψ, k]
    simp only [← zpow_mul]
    rw [hzsum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  let G : Set Fˣ := {x | ∀ α ∈ S, x ^ (2 * k α) ≠ 1}
  have hmaps : Set.MapsTo ψ G (offRootWalls R a F χ) := by
    intro x hx α hα
    simp only [perturbationBase, rootBase, heval]
    rw [Ne, AbsoluteValue.eq_zero, sub_eq_zero]
    intro h
    apply hx α hα
    ext
    rw [two_mul, zpow_add, Units.val_mul, Units.val_one]
    nth_rewrite 2 [h]
    exact mul_inv_cancel₀ (Units.ne_zero _)
  have hG : (1 : Fˣ) ∈ closure G := by
    rw [Units.isEmbedding_val₀.closure_eq_preimage_closure_image, Set.mem_preimage]
    let D : Set F := insert 0 (⋃ α ∈ (S : Set a), {y : F | y ^ (2 * k α).natAbs = 1})
    have hD : D.Finite := by
      apply Set.Finite.insert
      apply Set.Finite.biUnion S.finite_toSet
      intro α hα
      have hpos : 0 < (2 * k α).natAbs :=
        Int.natAbs_pos.mpr (mul_ne_zero two_ne_zero (hμ α hα))
      refine (Polynomial.nthRoots (2 * k α).natAbs (1 : F)).toFinset.finite_toSet.subset
        fun y hy => ?_
      simpa [Multiset.mem_toFinset, Polynomial.mem_nthRoots hpos] using hy
    have hsub : Set.univ \ D ⊆ Units.val '' G := by
      rintro y ⟨-, hy⟩
      have hy0 : y ≠ 0 := fun h => hy (Or.inl h)
      refine ⟨Units.mk0 y hy0, ?_, rfl⟩
      intro α hα h
      apply hy
      refine Or.inr (Set.mem_iUnion₂.mpr ⟨α, hα, ?_⟩)
      have hn : (Units.mk0 y hy0) ^ (2 * k α).natAbs = 1 := by
        rcases Int.natAbs_eq (2 * k α) with h' | h'
        · rw [h', zpow_natCast] at h
          exact h
        · rw [h', zpow_neg, inv_eq_one, zpow_natCast] at h
          exact h
      simpa using congrArg Units.val hn
    have hdense : Dense (Set.univ \ D) := dense_univ.sdiff_finite hD
    have h1 : ((1 : Fˣ) : F) ∈ closure (Set.univ \ D) := by
      rw [hdense.closure_eq]
      trivial
    exact closure_mono hsub h1
  have hcl := map_mem_closure hψ hG hmaps
  rw [hψ1] at hcl
  exact mem_closure_iff_nhdsWithin_neBot.mp hcl

end Langlands.TraceFormula.Local
