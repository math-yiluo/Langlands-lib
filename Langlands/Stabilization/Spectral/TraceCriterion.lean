import Langlands.Stabilization.Spectral.FullSeparation
import Langlands.Stabilization.Spectral.InducedCentre
import Langlands.Stabilization.Spectral.CharacterSpectrum
import Langlands.TraceFormula.TwistedDiscrete.HilbertSchmidtCount
import Langlands.TraceFormula.TwistedDiscrete.ResidualTraceClass

/-! # Trace estimates sufficient for separation at every label -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Shimura Langlands.Shimura.LevelHecke
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open Langlands.Analysis.OperatorIdeals Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Spectral

universe u w z

/-- Separation at height zero, with the proper contribution given both by the
integral of the MW sum and by the semistandard Weyl weights on the fibre. -/
def SeparatesAtEveryLabel
    {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A]
    {D : InductionData F G} {B : Datum D.hG A} {κ : Type w}
    (R : ProperFamily D B κ) (h : ProperInputs.{w})
    [Fintype κ] [∀ l, Fintype (RegularClass (R.levi l))] : Prop :=
  Nonempty (Slice B) ∧
  ∀ (S : Slice B) (L : AdelicLevels F G) (V : Finset (Langlands.Global.FinitePlace F))
    (s : Label F G D.hsmooth) {J : Type z} (f : J → AdelicGroupPoints F G → ℂ)
    (_ : ∀ t, IsRestrictedTensor D.hsmooth L.L V (f t)),
    let P := R.terms h s L.L V
    let r := canonicalLabel B.ξ B.continuous_ξ s
    (B.ξ = 1 → r = s) ∧ R.Realizes h P.transferOp ∧
    R.Standard (fun i => (P.intertwiningOp i : (R.Q i).Space →L[ℂ] (R.P i.1).Space)) ∧
    ∃ (hf : ∀ t, Integrable (f t) Measure.haar)
      (hs : ∀ t, Integrable (fun g => B.splitTest (f t) (g, 0)) S.measure),
      let rem := fun t => R.orbitSum h S s L.L V (hs t)
      (∀ t, IntegrableTraces s L.L V B P (hf t)) ∧
      (∀ t i, IsTraceClass (R.fibreOp h S s L.L V (hs t) i)) ∧
      (∀ t T W, R.Realizes h T → R.Standard W →
        let g := fun p => R.mwSum h s L.L V (hf t) p T W
        Integrable g ∧ (∫ p, g p) = rem t) ∧
      DiscreteTermSeparation (fun t => coefficient s L.L V B P (hf t) 0) rem
          (fun t => integratedOperator S.measure (norm_canonicalL2RightAction D.hG)
            (fun x => (continuous_canonicalL2RightAction_orbit D.hG x).aestronglyMeasurable)
            (SelectedFourier.shift B.ξ 1 (fun g => B.splitTest (f t) (g, 0)))
            (SelectedFourier.integrable_shift 1
              (continuous_subtype_val.comp B.continuous_ξ).aestronglyMeasurable (hs t)))
          B.U (levelSelectedParts D.hG D.hsmooth r.ν L.L V r.c)

/-- Trace class on the canonical discrete spectrum and Hilbert–Schmidt tests on
the untwisted induced spaces suffice at every label. -/
def TraceCriterionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A]
    {D : InductionData F G} {B : Datum D.hG A} {κ : Type w}
    (R : ProperFamily D B κ),
    ∃ (h : ProperInputs.{w}) (m : Fintype κ) (n : ∀ l, Fintype (RegularClass (R.levi l))),
    letI := m
    letI := n
    CanonicalDiscreteTraceClass D.hG → (∀ l, HasHilbertSchmidtTests (R.source h l).ρ) →
      SeparatesAtEveryLabel.{u,w,z} R h

end Langlands.Stabilization.Spectral
