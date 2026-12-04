import Langlands.TraceFormula.ArchimedeanUnitaryCharacterSeparationStatement
import Langlands.TraceFormula.RestrictedSpectralExpansion

/-! # Archimedean operators of a restricted spectral summand in a matrix chart -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

open MeasureTheory CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.Analysis Langlands.Analysis.OperatorIdeals
open ArchimedeanUnitary

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local instance : MeasurableSpace (InfiniteAdelicGL F n) :=
  ArchimedeanGL.borelMeasurableSpace F n
local instance : BorelSpace (InfiniteAdelicGL F n) :=
  ArchimedeanGL.borelMeasurableSpace_borelSpace F n

section Chart

variable {M : Type} [Group M] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  (e : M ≃ₜ* InfiniteAdelicGL F n)

/-- The Haar measure on an archimedean group pulled back from its matrix chart. -/
def archimedeanChartHaar : Measure M :=
  Measure.map e.symm (ArchimedeanGL.leftHaarMeasure F n)

instance [IsTopologicalGroup M] : (archimedeanChartHaar e).IsHaarMeasure :=
  e.symm.isHaarMeasure_map _

theorem measurePreserving_archimedeanChart :
    MeasurePreserving e (archimedeanChartHaar e) (ArchimedeanGL.leftHaarMeasure F n) :=
  ⟨e.continuous.measurable,
    MeasurableEquiv.map_map_symm e.toHomeomorph.toMeasurableEquiv⟩

/-- Smooth compact kernels extend to integrable tests on the group in the chart. -/
theorem integrable_archimedeanKernel_pullback (f : ArchimedeanGL.SmoothCompactKernel F n) :
    Integrable (fun x => f.val.val (e x)) (archimedeanChartHaar e) :=
  (measurePreserving_archimedeanChart e).integrable_comp_of_integrable
    ((ArchimedeanGL.kernelToContinuousMap F n f).continuous.integrable_of_hasCompactSupport
      (ArchimedeanGL.smoothCompactKernel_hasCompactSupport F n f))

end Chart

namespace RestrictedTraceSummand

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {hG : IsConnectedReductive G}
  [∀ p : Langlands.Global.FinitePlace F, TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr p))]
  {U : ∀ p : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p))}
  {hU : ∀ p, IsCompact (U p : Set (PlaceGroupPoints F G (.inr p)))}
  {μp : ∀ p : Langlands.Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr p))}
  [∀ p, (μp p).IsHaarMeasure]
  {P : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G))} [CompleteSpace P]
  (e : InfiniteAdelicGroupPoints F G ≃ₜ* InfiniteAdelicGL F n)
  (A : RestrictedTraceSummand hG U hU μp (archimedeanChartHaar e) P)

/-- The archimedean action in matrix coordinates. -/
def chartedInfiniteRepresentation : InfiniteAdelicGL F n →* (A.H →L[ℂ] A.H) :=
  A.σ.comp e.symm.toMonoidHom

/-- Transport to the matrix group preserves unitary irreducibility. -/
theorem chartedInfiniteRepresentation_irreducible :
    IsIrreducibleUnitaryRepresentation (A.chartedInfiniteRepresentation e) := by
  refine ⟨⟨?_, ?_⟩, A.infiniteIrreducible.1, ?_⟩
  · exact A.continuous.comp (e.symm.continuous.comp continuous_fst |>.prodMk continuous_snd)
  · intro g x y
    let i : A.H →ₗᵢ[ℂ] A.H :=
      { toLinearMap := (A.σ (e.symm g)).toLinearMap
        norm_map' := A.norm_apply (e.symm g) }
    exact i.inner_map_map x y
  · intro W hW hstable
    refine A.infiniteIrreducible.2 W hW fun g x hx => ?_
    have h := hstable (e g) x hx
    change A.σ (e.symm (e g)) x ∈ W at h
    rwa [e.symm_apply_apply] at h

/-- The archimedean occurrence intertwines the matrix action with the inclusion
of archimedean points through the inverse chart. -/
theorem chartedInfiniteOccurrence :
    ∃ j : A.H →ₗᵢ[ℂ] Lp ℂ 2 (canonicalMeasure F G), (∀ x, j x ∈ P) ∧
      ∀ g x, j (A.chartedInfiniteRepresentation e g x) =
        canonicalL2RightAction F G centralSplitTorusCharacter hG (ofInfinite F G (e.symm g)) (j x) := by
  obtain ⟨j, hj, hact⟩ := A.infiniteOccurrence
  exact ⟨j, hj, fun g x => hact (e.symm g) x⟩

/-- Any unitarily equivalent matrix representation has the same isometric occurrence. -/
theorem chartedInfiniteOccurrence_of_unitarilyEquivalent {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {σ : InfiniteAdelicGL F n →* (H →L[ℂ] H)}
    (h : UnitarilyEquivalent (A.chartedInfiniteRepresentation e) σ) :
    ∃ j : H →ₗᵢ[ℂ] Lp ℂ 2 (canonicalMeasure F G), (∀ x, j x ∈ P) ∧
      ∀ g x, j (σ g x) =
        canonicalL2RightAction F G centralSplitTorusCharacter hG (ofInfinite F G (e.symm g)) (j x) := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨j, hj, hact⟩ := A.chartedInfiniteOccurrence e
  refine ⟨j.comp u.symm.toLinearIsometry, fun x => hj (u.symm x), ?_⟩
  intro g x
  change j (u.symm (σ g x)) = _
  have hu' : u.symm (σ g x) = A.chartedInfiniteRepresentation e g (u.symm x) := by
    apply u.injective
    rw [u.apply_symm_apply, hu, u.apply_symm_apply]
  rw [hu']
  exact hact g (u.symm x)

/-- The integrated operator computed with the pulled-back Haar measure is the
integrated operator of the transported representation. -/
theorem isIntegratedOperator_charted (f : ArchimedeanGL.SmoothCompactKernel F n) :
    IsIntegratedOperator (ArchimedeanGL.leftHaarMeasure F n)
      (A.chartedInfiniteRepresentation e) f
      (A.infiniteOperator (fun x => f.val.val (e x)) (integrable_archimedeanKernel_pullback e f)) := by
  intro x
  rw [infiniteOperator, integratedIsometricAction_apply]
  have he : MeasurePreserving e.toHomeomorph.toMeasurableEquiv
      (archimedeanChartHaar e) (ArchimedeanGL.leftHaarMeasure F n) :=
    measurePreserving_archimedeanChart e
  have h := he.integral_comp' (fun g => f.val.val g • A.σ (e.symm g) x)
  change (∫ g, f.val.val (e g) • A.σ (e.symm (e g)) x ∂archimedeanChartHaar e) =
    ∫ g, f.val.val g • A.σ (e.symm g) x ∂ArchimedeanGL.leftHaarMeasure F n at h
  change (∫ g, f.val.val (e g) • A.σ g x ∂archimedeanChartHaar e) =
    ∫ g, f.val.val g • A.σ (e.symm g) x ∂ArchimedeanGL.leftHaarMeasure F n
  rw [← h]
  exact integral_congr_ae (Filter.Eventually.of_forall fun g => by
    dsimp only
    rw [e.symm_apply_apply])

/-- The archimedean trace-class statement applies to the same operator that
occurs in the restricted spectral expansion. -/
theorem infiniteOperator_isTraceClass_of_chart (h : ArchimedeanUnitaryTraceClassStatement.{0, 0})
    (f : ArchimedeanGL.SmoothCompactKernel F n) :
    IsTraceClass (A.infiniteOperator (fun x => f.val.val (e x))
      (integrable_archimedeanKernel_pullback e f)) := by
  obtain ⟨B, hB, htrace⟩ := h F n (ArchimedeanGL.leftHaarMeasure F n) A.H
    (A.chartedInfiniteRepresentation e) (A.chartedInfiniteRepresentation_irreducible e) f
  convert htrace using 1
  exact ContinuousLinearMap.ext fun x => (A.isIntegratedOperator_charted e f x).trans (hB x).symm

end RestrictedTraceSummand

end Langlands.TraceFormula
