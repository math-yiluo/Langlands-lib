import Langlands.Analysis.FiniteMeasureRepresentation
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # The spectral probability measure of a commutative operator algebra -/

noncomputable section

open MeasureTheory WeakDual
open scoped InnerProductSpace ComplexConjugate IsMulCommutative

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

universe v

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

section Continuous

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]

private def realToComplex (f : C(X, ℝ)) : C(X, ℂ) := ⟨fun x => (f x : ℂ), by fun_prop⟩

private theorem exists_square_measure (T : C(X, ℂ) →⋆ₐ[ℂ] (E →L[ℂ] E))
    (v : E) (hv : ‖v‖ = 1) : ∃ μ : Measure X, IsProbabilityMeasure μ ∧
      ∀ f : C(X, ℂ), (∫ x, ‖f x‖ ^ 2 ∂μ) = (⟪v, T (star f * f) v⟫_ℂ).re := by
  let Λ : C(X, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => (⟪v, T (realToComplex f) v⟫_ℂ).re
      map_add' := by
        intro f g
        have ha : realToComplex (f + g) = realToComplex f + realToComplex g := by
          ext x; simp [realToComplex]
        rw [ha, map_add, add_apply, inner_add_right, Complex.add_re]
      map_smul' := by
        intro c f
        have hs : realToComplex (c • f) = (c : ℂ) • realToComplex f := by
          ext x; simp [realToComplex]
        rw [hs, map_smul, smul_apply, inner_smul_right,
          Complex.re_ofReal_mul, RingHom.id_apply, smul_eq_mul] }
  have hΛ (g : C(X, ℝ)) (hg : 0 ≤ g) : 0 ≤ Λ g := by
    let f : C(X, ℂ) := ⟨fun x => (Real.sqrt (g x) : ℂ), by fun_prop⟩
    have hf : realToComplex g = star f * f := by
      ext x
      have hx : 0 ≤ g x := hg x
      simp [f, realToComplex, ← Complex.ofReal_mul, Real.mul_self_sqrt hx]
    change 0 ≤ (⟪v, T (realToComplex g) v⟫_ℂ).re
    rw [hf, map_mul, map_star, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]
    change 0 ≤ ((‖T f v‖ : ℂ) ^ 2).re
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
    exact sq_nonneg _
  obtain ⟨μ, hμ, hrep⟩ := Analysis.FiniteMeasureRepresentation.exists_measure_of_nonneg Λ hΛ
  have hsq (f : C(X, ℂ)) : (∫ x, ‖f x‖ ^ 2 ∂μ) = (⟪v, T (star f * f) v⟫_ℂ).re := by
    let g : C(X, ℝ) := ⟨fun x => ‖f x‖ ^ 2, by fun_prop⟩
    have he : realToComplex g = star f * f := by
      ext x
      simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply, Complex.star_def]
      change ((‖f x‖ ^ 2 : ℝ) : ℂ) = _
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact (hrep g).trans (by change (⟪v, T (realToComplex g) v⟫_ℂ).re = _; rw [he])
  refine ⟨μ, ⟨?_⟩, hsq⟩
  have hh := hsq 1
  simp [inner_self_eq_norm_sq_to_K, hv] at hh
  exact (ENNReal.toReal_eq_one_iff _).mp hh

end Continuous

set_option maxHeartbeats 800000 in
/-- A vector state on commuting bounded operators is represented on the character
space of the closed image. Only the values on adjoint products are needed. -/
theorem exists_moment_spectrum {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
    [StarModule ℂ A] (hc : ∀ a b : A, a * b = b * a) (T : A →⋆ₐ[ℂ] (E →L[ℂ] E))
    (v : E) (hv : ‖v‖ = 1) :
    ∃ (X : Type v) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : MeasurableSpace X) (_ : BorelSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
      (χ : X → A →ₐ[ℂ] ℂ),
      (∀ a, Continuous fun x => χ x a) ∧ (∀ x a, χ x (star a) = conj (χ x a)) ∧
      ∀ a, (∫ x, ‖χ x a‖ ^ 2 ∂μ) = (⟪v, T (star a * a) v⟫_ℂ).re := by
  have : IsMulCommutative T.range := by
    refine .of_setLike_mul_comm ?_
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [← map_mul, hc, map_mul]
  let S := T.range.topologicalClosure
  have : IsClosed (S : Set (E →L[ℂ] E)) := StarSubalgebra.isClosed_topologicalClosure _
  let X := characterSpace ℂ S
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  let e : S ≃⋆ₐ[ℂ] C(X, ℂ) := gelfandStarTransform S
  let R : A →⋆ₐ[ℂ] S := T.codRestrict S fun a =>
    StarSubalgebra.le_topologicalClosure _ ⟨a, rfl⟩
  let P := S.subtype.comp e.symm.toStarAlgHom
  obtain ⟨μ, hμ, hrep⟩ := exists_square_measure P v hv
  let χ (x : X) : A →ₐ[ℂ] ℂ :=
    (ContinuousMap.evalStarAlgHom ℂ ℂ x).toAlgHom.comp (e.toStarAlgHom.comp R).toAlgHom
  refine ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, μ, hμ,
    χ, fun a => (e (R a)).continuous, fun x a => ?_, fun a => ?_⟩
  · change e (R (star a)) x = conj (e (R a) x)
    rw [map_star, map_star]; rfl
  · have he : P (star (e (R a)) * e (R a)) = T (star a * a) := by
      rw [← map_star, ← map_mul, ← map_star, ← map_mul]
      exact congrArg S.subtype (e.symm_apply_apply _)
    rw [← he]
    exact hrep (e (R a))

end Langlands.Stabilization.TwistedElliptic.TraceDensity
