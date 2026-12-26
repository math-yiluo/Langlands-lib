import Langlands.Stabilization.Spectral.SelectedMain
import Langlands.Stabilization.Spectral.SingleSummand
import Langlands.Stabilization.Spectral.TraceCriterion

/-! # Traces on outside-level fixed vectors at height zero -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.HarmonicAnalysis Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.SelectedTrace
open Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Spectral

universe u

/-- At height zero the integral of the main trace is the trace on the selected
fixed vectors. It is also the sum of the fixed traces of the selected isotypic
parts, and for a singleton of multiplicity one it is the fixed trace on that copy. -/
def SliceFixedTraceStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d : ℕ}
    (hsmooth : SmoothOfRelativeDimension d G.X.hom) {hG : IsConnectedReductive G}
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] {B : Datum hG A} (S : Slice B)
    (_ : ∀ g ∈ canonicalSubgroup F G, B.θ g ∈ canonicalSubgroup F G)
    (L : AdelicLevels F G) (V : Finset (Langlands.Global.FinitePlace F)),
    let K := CanonicalSelectedTrace.outside (G := G) L.L V
    (∀ k ∈ K, MeasurePreserving (fun g => k * g) S.measure S.measure) ∧
    ∀ {f : AdelicGroupPoints F G → ℂ}, IsRestrictedTensor hsmooth L.L V f →
    ∀ hf : Integrable f Measure.haar,
    let ρ := canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG
    let hρ := norm_canonicalL2RightAction hG
    let test := SelectedFourier.shift B.ξ 1 (fun g => B.splitTest f (g, 0))
    ∃ hk : Integrable test S.measure,
      let T := integratedOperator S.measure hρ
        (fun x => (continuous_canonicalL2RightAction_orbit hG x).aestronglyMeasurable)
        test hk ∘L B.U.toContinuousLinearEquiv.toContinuousLinearMap
      (∀ k ∈ K, ∀ x, ρ k (T x) = T x) ∧
      ∀ s : Label F G hsmooth,
        let r := canonicalLabel B.ξ B.continuous_ξ s
        let W := levelSelectedParts hG hsmooth r.ν L.L V r.c
        let main := ∫ p, operatorTrace (mainOp s L.L V B hf p)
        IsTraceClass (summandCompression (space W) T) ∧
        main = fixedTrace ρ hρ (space W) K T ∧
        HasSum (fun E : W => fixedTrace ρ hρ E.val.val K T) main ∧
        ∀ P : PointedIrreducible ρ,
          W = {⟨isotypicPart ρ hρ P.space, P.space, P.irreducible, rfl⟩} →
          Module.finrank ℂ (multiplicity hρ P) = 1 →
          main = fixedTrace ρ hρ P.space K T

end Langlands.Stabilization.Spectral
