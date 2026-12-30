import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Integration of continuous functions through a compact surjection -/

noncomputable section

open MeasureTheory CompactlySupportedContinuousMap
open scoped CompactlySupported

namespace Langlands.TraceFormula.Local.ConstantTerm

/-- Lift a finite measure through a continuous surjection of compact Hausdorff
spaces, with equality of integrals of continuous complex functions. -/
theorem compact_measure_lift {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (p : X → Y) (hp : Continuous p) (hs : Function.Surjective p)
    (ν : Measure Y) [IsFiniteMeasure ν] :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ ∀ f : Y → ℂ, Continuous f →
      (∫ y, f y ∂ν) = ∫ x, f (p x) ∂μ := by
  let A : C_c(Y, ℝ) →ₗ[ℝ] C_c(X, ℝ) := {
    toFun := fun g => ⟨⟨fun x => g (p x), g.continuous.comp hp⟩, HasCompactSupport.of_compactSpace _⟩
    map_add' := by intro f g; ext; rfl
    map_smul' := by intro c g; ext; rfl }
  have hinj : Function.Injective A := by
    intro f g h
    ext y
    obtain ⟨x, rfl⟩ := hs y
    exact congrArg (fun q : C_c(X, ℝ) => q x) h
  let e := LinearEquiv.ofInjective A hinj
  let F : C_c(X, ℝ) →ₗ.[ℝ] ℝ :=
    ⟨LinearMap.range A, (integralPositiveLinearMap ν).toLinearMap.comp e.symm.toLinearMap⟩
  let : PosSMulMono ℝ C_c(X, ℝ) :=
    ⟨fun _ ha _ _ h x => mul_le_mul_of_nonneg_left (h x) ha⟩
  let P := PointedCone.positive ℝ C_c(X, ℝ)
  have hF (g : C_c(Y, ℝ)) : F (e g) = ∫ y, g y ∂ν := by
    change (integralPositiveLinearMap ν) (e.symm (e g)) = _
    rw [e.symm_apply_apply]
    rfl
  have hn : ∀ x : F.domain, (x : C_c(X, ℝ)) ∈ P → 0 ≤ F x := by
    intro x
    obtain ⟨g, rfl⟩ := e.surjective x
    intro h
    rw [hF]
    apply integral_nonneg
    intro y
    obtain ⟨x, rfl⟩ := hs y
    exact (show 0 ≤ (A g) from h) x
  have hd : ∀ y, ∃ x : F.domain, (x : C_c(X, ℝ)) + y ∈ P := by
    intro y
    let g : C_c(Y, ℝ) := ⟨ContinuousMap.const Y ‖y.toContinuousMap‖,
      HasCompactSupport.of_compactSpace _⟩
    refine ⟨e g, ?_⟩
    change 0 ≤ A g + y
    intro x
    change 0 ≤ ‖y.toContinuousMap‖ + y x
    have hh := y.toContinuousMap.norm_coe_le_norm x
    exact neg_le_iff_add_nonneg.mp ((neg_le_abs (y x)).trans hh)
  obtain ⟨L, he, hL⟩ := riesz_extension P F hn hd
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ L hL
  let μ := RealRMK.rieszMeasure Λ
  have : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (RealRMK.rieszMeasure Λ))
  have hreal (g : Y → ℝ) (hg : Continuous g) :
      (∫ y, g y ∂ν) = ∫ x, g (p x) ∂μ := by
    let G : C_c(Y, ℝ) := ⟨⟨g, hg⟩, HasCompactSupport.of_compactSpace _⟩
    exact (hF G).symm.trans ((he (e G)).symm.trans (RealRMK.integral_rieszMeasure Λ (A G)).symm)
  refine ⟨μ, this, ?_⟩
  intro f hf
  have hf₁ : Integrable f ν := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf₂ : Integrable (fun x => f (p x)) μ :=
    (hf.comp hp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply Complex.ext
  · exact (integral_re hf₁).symm.trans
      ((hreal _ (Complex.continuous_re.comp hf)).trans (integral_re hf₂))
  · exact (integral_im hf₁).symm.trans
      ((hreal _ (Complex.continuous_im.comp hf)).trans (integral_im hf₂))

end Langlands.TraceFormula.Local.ConstantTerm
