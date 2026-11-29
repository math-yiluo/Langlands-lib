import Langlands.TraceFormula.IsotypicTrace.OccurrenceReduction
import Langlands.Representation.Archimedean.UnitaryCommutant
import Langlands.Representation.Archimedean.HilbertIntertwinerEvaluation

/-! # Hilbert-space isotypy from a single unitary occurrence -/

noncomputable section

universe uM uA uE uH uK

namespace Langlands.TraceFormula.RestrictedTensor

open Langlands.Archimedean

section Continuity

variable {M : Type uM} [Group M] [TopologicalSpace M]
  {H : Type uH} [NormedAddCommGroup H] [NormedSpace ℂ H]
  (σ : M →* (H →L[ℂ] H))

/-- Continuous orbit maps of a norm-preserving action give joint continuity. -/
theorem continuous_unitaryAction (hn : ∀ g x, ‖σ g x‖ = ‖x‖)
    (hc : ∀ x, Continuous fun g => σ g x) : Continuous fun p : M × H => σ p.1 p.2 := by
  apply continuous_prod_of_continuous_lipschitzWith' _ 1 _ hc
  intro g
  let J : H →ₗᵢ[ℂ] H := ⟨(σ g).toLinearMap, hn g⟩
  exact J.isometry.lipschitzWith

end Continuity

section Span

variable {M : Type uM} [Group M] {A : Type uA} [Group A]
  {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (π : A →* (E →L[ℂ] E)) (ι : M →* A) (σ : M →* (H →L[ℂ] H))

/-- Let every `a` be a product `ι y * c` with `c` commuting with the image of `ι`, and let every
closed `π`-invariant subspace be `⊥` or `⊤`. If there is a nonzero bounded intertwiner from `σ`
to `π ∘ ι`, the span of the ranges of all such intertwiners is dense. -/
theorem span_boundedIntertwiners_eq_top
    (hsplit : ∀ a, ∃ y c, a = ι y * c ∧ ∀ y', ι y' * c = c * ι y')
    (hirr : ∀ Q : Submodule ℂ E, IsClosed (Q : Set E) →
      (∀ a, ∀ x ∈ Q, π a x ∈ Q) → Q = ⊥ ∨ Q = ⊤)
    (J : boundedIntertwiners σ (π.comp ι)) (hJ : J.val ≠ 0) :
    (Submodule.span ℂ {z : E | ∃ (T : boundedIntertwiners σ (π.comp ι)) (x : H),
      z = T.val x}).topologicalClosure = ⊤ := by
  let L := Submodule.span ℂ {z : E | ∃ (T : boundedIntertwiners σ (π.comp ι)) (x : H),
    z = T.val x}
  apply (hirr L.topologicalClosure L.isClosed_topologicalClosure ?_).resolve_left
  · intro h
    apply hJ
    ext1 x
    have hx : J.val x ∈ L.topologicalClosure := L.le_topologicalClosure
      (Submodule.subset_span ⟨J, x, rfl⟩)
    rw [h] at hx
    exact (Submodule.mem_bot ℂ).mp hx
  · intro a
    obtain ⟨y, c, rfl, hc⟩ := hsplit a
    change L.topologicalClosure ≤ L.topologicalClosure.comap (π (ι y * c)).toLinearMap
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨T, x, rfl⟩
      let U : boundedIntertwiners σ (π.comp ι) := ⟨(π c).comp T.val, fun g z => by
        change π c (T.val (σ g z)) = π (ι g) (π c (T.val z))
        have hTg : T.val (σ g z) = π (ι g) (T.val z) := T.property g z
        rw [hTg]
        have h : π (c * ι g) = π (ι g * c) := congrArg π (hc g).symm
        rw [map_mul, map_mul] at h
        exact congrArg (fun S : E →L[ℂ] E => S (T.val z)) h⟩
      have hU : U.val (σ y x) = π (ι y) (U.val x) := U.property y x
      change π (ι y * c) (T.val x) ∈ L.topologicalClosure
      rw [map_mul]
      change π (ι y) (U.val x) ∈ L.topologicalClosure
      rw [← hU]
      exact L.le_topologicalClosure (Submodule.subset_span ⟨U, σ y x, rfl⟩)
    · exact L.isClosed_topologicalClosure.preimage (π (ι y * c)).continuous

end Span

section Schur

variable {M : Type uM} [Group M]
  {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type uK} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (π : M →* (E →L[ℂ] E)) (σ : M →* (H →L[ℂ] H)) (τ : M →* (K →L[ℂ] K))

private theorem equiv_of_nonzero_intertwiner
    (hσ : ∀ g x y, inner ℂ (σ g x) (σ g y) = inner ℂ x y)
    (hτ : ∀ g x y, inner ℂ (τ g x) (τ g y) = inner ℂ x y)
    (hiσ : IsTopologicallyIrreducible σ) (hiτ : IsTopologicallyIrreducible τ)
    (T : boundedIntertwiners τ σ) (hT : T.val ≠ 0) :
    ∃ U : K ≃ₗᵢ[ℂ] H, ∀ g x, U (τ g x) = σ g (U x) := by
  let : Nontrivial K := hiτ.1
  have hTadj := adjoint_mem_boundedIntertwiners τ σ hτ hσ T
  obtain ⟨c, hc⟩ := exists_eq_scalar_of_unitary_commute τ hτ hiτ (T.val.adjoint.comp T.val)
    (fun g => ContinuousLinearMap.ext fun z => by
      change T.val.adjoint (T.val (τ g z)) = τ g (T.val.adjoint (T.val z))
      rw [T.property]
      exact hTadj g _)
  have hcNorm : ‖c‖ = ‖T.val‖ ^ 2 := by
    simpa only [hc, norm_smul, ContinuousLinearMap.norm_id, mul_one, pow_two]
      using T.val.norm_adjoint_comp_self
  have hnorm (z : K) : ‖T.val z‖ = ‖T.val‖ * ‖z‖ := by
    have hinnerT : inner ℂ (T.val z) (T.val z) = c * inner ℂ z z := by
      rw [← T.val.adjoint_inner_right]
      change inner ℂ z ((T.val.adjoint.comp T.val) z) = _
      rw [hc, smul_apply, ContinuousLinearMap.id_apply, inner_smul_right]
    apply (sq_eq_sq₀ (norm_nonneg (T.val z)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    simpa only [inner_self_eq_norm_sq_to_K, norm_mul, norm_pow, RCLike.norm_ofReal,
      abs_norm, hcNorm, mul_pow] using congrArg norm hinnerT
  let s : ℂ := (‖T.val‖⁻¹ : ℝ)
  have hs : ‖s‖ = ‖T.val‖⁻¹ :=
    (Complex.norm_real _).trans (Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)))
  let U : K →ₗᵢ[ℂ] H :=
    { toLinearMap := s • T.val.toLinearMap
      norm_map' := fun z => by
        change ‖s • T.val z‖ = ‖z‖
        rw [norm_smul, hs, hnorm, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hT), one_mul] }
  have hU (g : M) (z : K) : U (τ g z) = σ g (U z) := by
    change s • T.val (τ g z) = σ g (s • T.val z)
    rw [T.property, map_smul]
  have hclosed : IsClosed (U.toLinearMap.range : Set H) :=
    U.isometry.isUniformInducing.isComplete_range.isClosed
  have hinv : ∀ g, ∀ z ∈ U.toLinearMap.range, σ g z ∈ U.toLinearMap.range := by
    rintro g _ ⟨z, rfl⟩
    exact ⟨τ g z, hU g z⟩
  rcases hiσ.2 _ hclosed hinv with h | h
  · obtain ⟨z, hz⟩ := exists_ne (0 : K)
    have hmem : U z ∈ U.toLinearMap.range := ⟨z, rfl⟩
    rw [h, Submodule.mem_bot] at hmem
    exact (hz (U.injective (hmem.trans U.map_zero.symm))).elim
  · exact ⟨LinearIsometryEquiv.ofSurjective U (LinearMap.range_eq_top.mp h), hU⟩

/-- Let `π`, `σ`, `τ` preserve the inner products, with `σ` and `τ` topologically irreducible,
and let the ranges of the bounded intertwiners from `σ` to `π` span a dense subspace. If there
is a nonzero bounded intertwiner from `τ` to `π`, then `τ` is isometrically equivalent to `σ`. -/
theorem unitary_isotypy
    (hπ : ∀ g x y, inner ℂ (π g x) (π g y) = inner ℂ x y)
    (hσ : ∀ g x y, inner ℂ (σ g x) (σ g y) = inner ℂ x y)
    (hτ : ∀ g x y, inner ℂ (τ g x) (τ g y) = inner ℂ x y)
    (hiσ : IsTopologicallyIrreducible σ) (hiτ : IsTopologicallyIrreducible τ)
    (hspan : (Submodule.span ℂ {z : E | ∃ (T : boundedIntertwiners σ π) (x : H),
      z = T.val x}).topologicalClosure = ⊤)
    (D : boundedIntertwiners τ π) (hD : D.val ≠ 0) :
    ∃ U : K ≃ₗᵢ[ℂ] H, ∀ g x, U (τ g x) = σ g (U x) := by
  obtain ⟨T, hT⟩ : ∃ T : boundedIntertwiners σ π, T.val.adjoint.comp D.val ≠ 0 := by
    by_contra! h
    apply hD
    ext1 x
    let L := innerSL ℂ (D.val x)
    have hker : (Submodule.span ℂ {z : E | ∃ (T : boundedIntertwiners σ π) (y : H),
        z = T.val y}).topologicalClosure ≤ L.ker := by
      apply Submodule.topologicalClosure_minimal _ _ L.isClosed_ker
      apply Submodule.span_le.mpr
      rintro _ ⟨T, y, rfl⟩
      change inner ℂ (D.val x) (T.val y) = 0
      rw [← ContinuousLinearMap.adjoint_inner_left]
      have hz : T.val.adjoint (D.val x) = 0 := congrArg (fun U : K →L[ℂ] H => U x) (h T)
      rw [hz, inner_zero_left]
    rw [hspan] at hker
    exact inner_self_eq_zero.mp (hker (Submodule.mem_top (x := D.val x)))
  let U : boundedIntertwiners τ σ := ⟨T.val.adjoint.comp D.val, fun g x => by
    change T.val.adjoint (D.val (τ g x)) = σ g (T.val.adjoint (D.val x))
    rw [D.property]
    exact adjoint_mem_boundedIntertwiners σ π hσ hπ T g _⟩
  exact equiv_of_nonzero_intertwiner σ τ hσ hτ hiσ hiτ U hT

end Schur

end Langlands.TraceFormula.RestrictedTensor
