import Langlands.TraceFormula.Ordinary.ChamberRatios
import Langlands.TraceFormula.Ordinary.SectionSplitting
import Mathlib.MeasureTheory.Measure.Haar.Disintegration

/-! # Regularity of the outside chamber factors for almost every twist -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

open Langlands.GMFamily Filter MeasureTheory
open scoped Classical Topology RealInnerProductSpace

namespace Langlands.TraceFormula.Ordinary

open OutsideSplitting OutsideEstimate OutsideRatios ChamberSplitting

theorem OutsideRatios.PartialL.ae_domain (f : PartialL) : ∀ᵐ t : ℝ, t ∈ f.domain := by
  have hd : IsDiscrete f.domainᶜ := by
    refine isDiscrete_iff_nhdsNE.mpr fun t _ => ?_
    rw [inf_principal_eq_bot, compl_compl]
    exact f.eventually_domain t
  have hc := (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete hd
  exact ae_iff.mpr (hc.measure_zero volume)

theorem ChamberSplitting.ae_regularSet {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (R : Finset E) (a L : Submodule ℝ E) (F : E → PartialL)
    (μ : Measure ↥(a ⊓ Lᗮ)) [μ.IsAddHaarMeasure] :
    ∀ᵐ x ∂μ, x ∈ regularSet R a (fun β => (F β).domain) L := by
  refine (eventually_all_finset R).mpr ?_
  intro α _
  by_cases hn : restrictedRoot a α = 0
  · exact ae_of_all _ fun _ h => (h hn).elim
  by_cases hu : (restrictedRoot a α : E) ∈ Lᗮ
  · let φ := (innerSL ℝ (restrictedRoot a α : E)).comp (a ⊓ Lᗮ).subtypeL
    let v : ↥(a ⊓ Lᗮ) := ⟨restrictedRoot a α, (restrictedRoot a α).property, hu⟩
    have hv : φ v ≠ 0 := (real_inner_self_pos.mpr hn).ne'
    have hs : Function.Surjective φ.toLinearMap := by
      intro t
      exact ⟨(t / φ v) • v, show φ _ = t by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
    have he := (ae_comp_linearMap_mem_iff φ.toLinearMap μ volume hs
      (F α).open_domain.measurableSet).mpr (F α).ae_domain
    exact he.mono fun _ hx _ _ => hx
  · exact ae_of_all _ fun _ _ h => (hu h).elim

namespace LeviInputs.Level.SectionFamily

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar OutsideData.normed OutsideData.inner OutsideData.finite
  OutsideData.measurable OutsideData.borel

universe w

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {N M : S.Levi}
  (D : OutsideData C) (h : M ≤ N) (σ : C.Spherical M)

/-- The half-shift family for the same partial L-functions used to define the
continued Satake coefficient of a spherical label. -/
def outsideChambers (η : L.RelativeTwists h) : Family (D.a M) :=
  OutsideRatios.family (D.a M) (D.positive M ∩ subsystem D.R (D.a N))
    (partialRatios (D.products M σ).choose) (D.parameter h η)

theorem ae_representative :
    ∀ᵐ η ∂P.axis h, Nonempty (Representative (subsystem D.R (D.a N)) (D.a M)
      (outsideChambers D h σ η) (projectedRatio D h σ η)) := by
  have := D.haar h
  have hr := ae_regularSet D.R (D.a M) (D.a N) (D.products M σ).choose
    ((P.axis h).map (D.parameter h))
  filter_upwards [ae_of_ae_map (D.parameter h).measurable.aemeasurable hr] with η hη
  exact partial_representative D.roots (D.levi M) (D.parabolic M) (D.above h)
    (D.products M σ).choose_spec.2 hη

end LeviInputs.Level.SectionFamily
end Langlands.TraceFormula.Ordinary
