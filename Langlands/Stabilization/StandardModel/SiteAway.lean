import Langlands.Stabilization.StandardModel.SiteDetection
import Langlands.Stabilization.StandardModel.SiteLevi
import Langlands.Endoscopy.Tempered.CriticalExpansionStatement

/-! # Other sites of a critical expansion -/


noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data Langlands.Endoscopy.Generic Langlands.Endoscopy.Tempered
open Langlands.Stabilization
open Langlands.Stabilization.Global HeckeSpectrum Spectral
open Filter Langlands.TraceFormula.TwistedDiscrete
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
open Langlands.Endoscopy.Global Spectral.AdelicTwist.Stability

namespace Langlands.Stabilization.StandardModel
open HeckeDiagram Endoscopy.Tempered.WeakGlobalization
universe B r₁ u₁ v₁ w₁ i w v V₁ p₁ p₂ p₃
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000
open SiteDetection CriticalTrace ParameterImage

/-- Tests off the principal site or the selected pair. Only a detected
second site in the several-block regular branch needs proper Levi data. -/
def SiteAwayStatement : Prop :=
  SiteDetectionStatement.{B,r₁,u₁,v₁,w₁,i,w,v} → SiteLeviStatement.{i,w,B,0,v,0,V₁} →
  HeckeMultiplicityStatement.{0} →
  SiteParityStatement.{i,w,B,0,v} → SiteSourcesStatement.{i,w,B,0,v} →
  HeckeBlocksStatement.{B} → HeckeInductionStatement.{B,0,0} →
  ∀ {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
    {C : CuspidalData.{B}} {n : ℕ} {X : HeckeStage F} {Φ : HeckeParameter X E C n}
    {Idx : Type u₁} {A : Diagram.{r₁,u₁} F Idx} {D : HeckeDiagram A}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w₁}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v₁,w₁} T K ram I}
    {B : AdelicEndoscopicFamily.{v₁,w₁,v₁,w₁,0} S} {P : D.Twisted B}
    {N : AdelicSpectralNorms T} {d : I → ℂ} {O : AutomorphicModel X.D}
    (Y : P.SpectralExpansion Φ N d O) {Z : P.SimpleSites} {R : HeckeRanks F E C}
    (Q : Z.Spectra Φ R) (h : D.Inputs) (φ : LinearParameters C n)
    (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{0,V₁,0}) (σ : SigmaStatement)
    (M : ∀ j : Z.simple, (Z.family Φ h Y.W').system.Test j.val →ₗ[ℂ] ℂ)
    {I₀ : Type i} [Fintype I₀] {W : Type w} [Group W] [TopologicalSpace W]
    {L : LocalData I₀ W} {Ω : Type v} [AddCommGroup Ω]
    (P₀ : SiteParity.Data C Z.simple Ω) (A₀ : L.Simple C) (e : Z.simple) (regime : Regime),
    A₀.Assembled → L.signs.Pattern regime → φ.val.val = A₀.param →
    P₀.target e = L.target → P₀.det A₀.param = P₀.character e →
    R.Below n → Φ.Separates → Function.Injective Φ.c →
    (∀ j, j ≠ e → Sources Y Q h φ M P₀ A₀ j) →
    let J := Z.family Φ h Y.W'
    let tests := onSupport.{B,V₁,p₁,p₂,p₃,r₁,u₁,v₁,w₁} Y Q h φ hs ha σ M
    let rest := ∀ j : Z.simple, j.val ∉ ({e.val} : Finset B.J) → tests.other j
    (regime = .regular → 2 ≤ Fintype.card I₀ →
      (∀ j : Z.simple, j ≠ e → Detected Y Q h φ M j → SiteParity.Second P₀ A₀ e j regime →
        ∃ (R₀ : Type V₁) (_inst : Group R₀)
          (ψ : ParameterImage (datumLGroup (J.datum j.val)) R₀) (p : FinitePlace F)
          (X₀ : ComponentForms ψ (P.system.Y j.val).D (J.σ j.val) p),
          Nonempty (Determinants (SiteLevi.signsAt L (P₀.target j)) ψ) ∧
          (∃ B₀ : ∀ a, SiteLevi.Factor A₀ E a, SiteLevi.Descends B₀ X₀) ∧
          tests.regroup j X₀) → rest) ∧
    (∀ b : Z.simple, b ≠ e → P₀.character b = P₀.character e →
      ∀ j : Z.simple, j.val ∉ ({e.val, b.val} : Finset B.J) → tests.other j) ∧
    (regime ≠ .regular → ¬ (regime = .symplecticDouble ∧ Fintype.card I₀ = 1) → rest)

end Langlands.Stabilization.StandardModel
