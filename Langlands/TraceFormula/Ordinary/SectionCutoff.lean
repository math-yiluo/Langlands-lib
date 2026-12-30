import Langlands.TraceFormula.Ordinary.TestAgreement
import Langlands.TraceFormula.Ordinary.SectionPairing

/-! # Extending a section weight from the image of a test -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3500000

open MeasureTheory Langlands.Analysis.OperatorIdeals
open scoped Classical InnerProductSpace

namespace Langlands.TraceFormula.Ordinary

universe v w

namespace WeightedOperators

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (T : WeightedOperators.{v} V)
  (f : V) {S : Submodule ℂ T.space} (hs : (T.action f).range ≤ S)
  (hf : FiniteDimensional ℂ (T.action f).range) (R : S →ₗ[ℂ] T.space)

/-- Restrict a linear weight to the test image and extend it by zero on
the orthogonal complement. The action is unchanged on all tests. -/
def testCutoff : WeightedOperators.{v} V :=
  letI := hf
  { T with
    weight := (LinearMap.toContinuousLinearMap (R.comp (Submodule.inclusion hs))).comp
      (T.action f).range.orthogonalProjectionOnto }

theorem testCutoff_apply (y : (T.action f).range) :
    (T.testCutoff f hs hf R).weight y.val = R (Submodule.inclusion hs y) := by
  let _ := hf
  change R (Submodule.inclusion hs ((T.action f).range.orthogonalProjectionOnto y.val)) = _
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

theorem testCutoff_finite :
    FiniteDimensional ℂ (T.testCutoff f hs hf R).weight.range := by
  let _ := hf
  let W : T.space →L[ℂ] T.space := (T.testCutoff f hs hf R).weight
  have hr : W.range ≤
      LinearMap.range (R.comp (Submodule.inclusion hs)) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨(T.action f).range.orthogonalProjectionOnto x, rfl⟩
  have hfin := LinearMap.finiteDimensional_range (R.comp (Submodule.inclusion hs))
  have hW := Submodule.finiteDimensional_of_le hr
  exact hW

theorem testCutoff_norm {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y : (T.action f).range, ‖R (Submodule.inclusion hs y)‖ ≤ c * ‖y‖) :
    ‖(T.testCutoff f hs hf R).weight‖ ≤ c := by
  let _ := hf
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  exact (h ((T.action f).range.orthogonalProjectionOnto x)).trans
    (mul_le_mul_of_nonneg_left ((T.action f).range.norm_orthogonalProjectionOnto_apply_le x) hc)

/-- Only values of the linear weight on test vectors enter the comparison. -/
theorem testCutoff_agrees (U : WeightedOperators.{w} V) (e : T.space ≃ₗᵢ[ℂ] U.space)
    (c : ℂ) (ha : ∀ x, U.action f (e x) = c • e (T.action f x))
    (hw : ∀ y : (T.action f).range, U.weight (e y.val) = e (R (Submodule.inclusion hs y))) :
    (T.testCutoff f hs hf R).AgreesAt U f c := by
  refine ⟨e, ha, fun y hy => ?_⟩
  exact (hw ⟨y, hy⟩).trans (congrArg e (T.testCutoff_apply f hs hf R ⟨y, hy⟩)).symm

/-- A finite sum on the image of the action computes the weighted trace. -/
theorem testCutoff_trace {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ (T.action f).range) :
    (T.testCutoff f hs hf R).trace f =
      ∑ i, ⟪(b i).val, T.action f (R (Submodule.inclusion hs (b i)))⟫_ℂ := by
  let _ := hf
  let p := (T.action f).codRestrict (T.action f).range (fun x => ⟨x, rfl⟩)
  let j := LinearMap.toContinuousLinearMap (R.comp (Submodule.inclusion hs))
  let W : T.space →L[ℂ] T.space := (T.testCutoff f hs hf R).weight
  have he : W ∘L T.action f = j ∘L p := by
    apply ContinuousLinearMap.ext
    intro x
    exact T.testCutoff_apply f hs hf R (p x)
  change operatorTrace (W ∘L T.action f) = _
  rw [he, (operatorTrace_finite_compression j p).2, operatorTrace_eq_sum_diagonal b]
  rfl

end WeightedOperators

namespace LeviInputs.Level.SectionFamily.CompactModel

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {N M : S.Levi} {h : M ≤ N}
  {A : SectionFamily.{v,w} C N} (U : A.CompactModel M h)
  (hp : (C.component M).FiniteProfiles t) (σ : (C.component M).support t)
  (f : L.Tests N) (η : L.RelativeTwists h)

include U in
theorem level_sections : ((A.system.atLevel M h σ η).action f).range ≤
    (A.selected M h σ η).sections := by
  rintro _ ⟨v, rfl⟩
  exact U.smooth ⟨σ.val, σ.property.1⟩ η ((L.atLevi N).lift f) v

include U hp in
theorem finite_level_range :
    FiniteDimensional ℂ ((A.system.atLevel M h σ η).action f).range := by
  let g := (L.atLevi N).lift f
  let π : (C.component M).unrestricted t := ⟨σ.val, σ.property.1⟩
  obtain ⟨n, p, hs⟩ := (B.group N).A.D.exists_samples g
  obtain ⟨b, hb⟩ := (B.group N).A.D.exists_profileBound (B.between h) (C.component M)
    U.compatible g
  exact ((A.model M h π η).rank_bound (π := π) (C.component N).dg hs hb hp
    (U.smooth π η g) (U.determined π η)).1

/-- The bounded operator model at `f` for a weight given on sections. -/
def atTest (R : (A.selected M h σ η).sections →ₗ[ℂ] (A.selected M h σ η).E) :
    WeightedOperators.{v} (L.Tests N) :=
  (A.system.atLevel M h σ η).testCutoff f (U.level_sections σ f η)
    (U.finite_level_range hp σ f η) R

theorem atTest_apply (R : (A.selected M h σ η).sections →ₗ[ℂ] (A.selected M h σ η).E)
    (x : (A.selected M h σ η).E) :
    (U.atTest hp σ f η R).weight ((A.system.atLevel M h σ η).action f x) =
      R ⟨_, U.smooth ⟨σ.val, σ.property.1⟩ η ((L.atLevi N).lift f) x⟩ :=
  (A.system.atLevel M h σ η).testCutoff_apply f (U.level_sections σ f η)
    (U.finite_level_range hp σ f η) R ⟨_, x, rfl⟩

end LeviInputs.Level.SectionFamily.CompactModel
end Langlands.TraceFormula.Ordinary
