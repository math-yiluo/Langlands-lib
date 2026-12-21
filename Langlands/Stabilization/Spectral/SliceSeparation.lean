import Langlands.Stabilization.Spectral.SliceTraceClass
import Langlands.TraceFormula.TwistedDiscrete.NormalizedSliceTrace

/-! # The discrete coefficient as a trace on the zero fibre plus the proper integral -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Spectral

universe u w z

/-- Separation over an arbitrary family of tests admitting Fourier inversion in the
height variable and satisfying the joint trace norm estimates. -/
def SliceSeparationStatement : Prop :=
  SliceTraceClassStatement.{0,0,u} →
  TraceNormBoundsStatement.{0,0,0,0,0} →
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d : ℕ}
    {hsmooth : SmoothOfRelativeDimension d G.X.hom} {hG : IsConnectedReductive G}
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A]
    (labels : Set (Label F G hsmooth)) (s : labels)
    (L : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
    (V : Finset (Langlands.Global.FinitePlace F)) (B : Datum hG A)
    {κ : Type w} [Fintype κ]
    {levi : κ → LeviDatum (AdelicGroupPoints F G) (AdelicGroupPoints.rationalSubgroup F G) B.θ}
    [∀ l, Fintype (RegularClass (levi l))]
    {HP : κ → Type} [∀ l, NormedAddCommGroup (HP l)] [∀ l, InnerProductSpace ℂ (HP l)]
    [∀ l, CompleteSpace (HP l)] [∀ l, TopologicalSpace.SeparableSpace (HP l)]
    {HQ : (Σ l, RegularClass (levi l)) → Type} [∀ i, NormedAddCommGroup (HQ i)]
    [∀ i, InnerProductSpace ℂ (HQ i)] [∀ i, CompleteSpace (HQ i)]
    (P : ProperTerms (Measure.haar : Measure (AdelicGroupPoints F G)) B.θ B.ω B.a
      (AdelicGroupPoints.rationalSubgroup F G) levi HP HQ)
    (S : Slice B)
    (hθ : ∀ g ∈ canonicalSubgroup F G, B.θ g ∈ canonicalSubgroup F G)
    (_ : ∀ g, B.θ g ∈ AdelicGroupPoints.rationalSubgroup F G ↔
      g ∈ AdelicGroupPoints.rationalSubgroup F G)
    (_ : ∀ l x y, P.ρP l (B.lift x) y = y)
    {J : Type z} (f : J → AdelicGroupPoints F G → ℂ)
    (hf : ∀ t, Integrable (f t) (Measure.haar : Measure (AdelicGroupPoints F G)))
    (hr : ∀ t, S.FourierRegular (f t)),
    (∀ t, TraceNormEstimate (fun (j : labels) p => mainOp j.val L V B (hf t) p)) →
    (∀ t i, TraceNormEstimate (fun (j : labels) p => (piDisc j.val L V B P (hf t) p).proper i)) →
    (∀ t, IntegrableTraces s.val L V B P (hf t)) ∧
    DiscreteTermSeparation (fun t => coefficient s.val L V B P (hf t) 0)
      (fun t => ∫ p, (selected s.val L V B P).remainder (B.test (f t)) (B.integrable_test (hf t)) p)
      (fun t => S.operator (hf t) (hr t) B.norm_action B.orbit (B.action_lift hθ))
      B.U (s.val.parts L V B.action B.norm_action)

end Langlands.Stabilization.Spectral
