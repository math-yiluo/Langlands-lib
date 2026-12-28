import Langlands.Stabilization.StandardModel.SiteSources
import Langlands.Stabilization.Global.HeckeFromMWParameters

/-! # Which simple sites can contribute? -/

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
universe B r₁ u₁ v₁ w₁ i w v
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000

namespace SiteDetection
variable
    {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
    {C : CuspidalData.{B}} {n : ℕ} {X : HeckeStage F} {Φ : HeckeParameter X E C n}
    {Idx : Type u₁} {A : Diagram.{r₁,u₁} F Idx} {D : HeckeDiagram A}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w₁}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v₁,w₁} T K ram I}
    {B : AdelicEndoscopicFamily.{v₁,w₁,v₁,w₁,0} S} {P : D.Twisted B}
    {N : AdelicSpectralNorms T} {d : I → ℂ} {O : AutomorphicModel X.D}
    (Y : P.SpectralExpansion Φ N d O) {Z : P.SimpleSites} {R : HeckeRanks F E C}
    (Q : Z.Spectra Φ R) (h : D.Inputs) (φ : LinearParameters C n)
    (M : ∀ j : Z.simple, (Z.family Φ h Y.W').system.Test j.val →ₗ[ℂ] ℂ)

/-- The three possible contributions on the complement of the selected sites. -/
def Detected (j : Z.simple) : Prop :=
    let J := Z.family Φ h Y.W'
    let t := Φ.t φ
    let c := Φ.c φ
    let ht := Φ.t_nonneg φ
    let G := J.stage j
    let q := G.T.transfer.val
    let U := Z.properSystem Φ R h j t ht (Q.products j t ht) Y.expansions
    let _ := Z.affine j.val
    let _ := Z.finiteType j.val
    let a := Q.model j
    (∃ (V : Finset (FinitePlace F)) (hv : G.X.V ⊆ V),
      let δ := a.discrete.level V hv
      ∃ z ∈ δ.fibre (q ∘ classOf) t c, ∃ k : a.H.family.Pair,
        ((selected (δ.label z) G.X.U.K V a.H.B (a.H.terms V)).selected k.1).Nonempty) ∨
      (∃ e, ∃ g : (U.B.Y e).D.space, g.val ∈ (U.B.Y e).D.symmetric (U.σ e) ∧
        (U.B.Y e).component (q ∘ (U.B.M e).T.transfer.val) (U.C' e) c g ≠ 0) ∨ M j ≠ 0

/-- Compatibility of lower terms at one site, retaining the actual fibre,
proper transfers on symmetric tests and the predicted distribution. -/
def Sources {I₀ : Type i} [Fintype I₀] {W : Type w} [Group W] [TopologicalSpace W]
    {L : LocalData I₀ W} {Ω : Type v} [AddCommGroup Ω]
    (P₀ : SiteParity.Data C Z.simple Ω) (A₀ : L.Simple C) (j : Z.simple) : Prop :=
    let J := Z.family Φ h Y.W'
    let t := Φ.t φ
    let c := Φ.c φ
    let ht := Φ.t_nonneg φ
    let G := J.stage j
    let q := G.T.transfer.val
    let U := Z.properSystem Φ R h j t ht (Q.products j t ht) Y.expansions
    let _ := Z.affine j.val
    let _ := Z.finiteType j.val
    let a := Q.model j
    (∀ (V : Finset (FinitePlace F)) (hv : G.X.V ⊆ V),
      SiteSources.Inducing P₀ A₀ j Φ R φ a.H (a.discrete.level V hv) q) ∧
    (∀ e, ∀ g : (U.B.Y e).D.space, g.val ∈ (U.B.Y e).D.symmetric (U.σ e) →
      SiteSources.Product P₀ A₀ j Φ R φ
        ((U.B.Y e).component (q ∘ (U.B.M e).T.transfer.val) (U.C' e) c g)) ∧
    (M j ≠ 0 → ∃ ψ : LinearParameters C n, Φ.c ψ = c ∧ P₀.Supports A₀ j ψ.val.val)

end SiteDetection
open SiteDetection

/-- A detected site away from the principal site is the unique possible
second site. Selecting the two sites of a common character excludes all
three kinds of contribution on their complement. -/
def SiteDetectionStatement : Prop :=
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
    (M : ∀ j : Z.simple, (Z.family Φ h Y.W').system.Test j.val →ₗ[ℂ] ℂ)
    {I₀ : Type i} [Fintype I₀] {W : Type w} [Group W] [TopologicalSpace W]
    {L : LocalData I₀ W} {Ω : Type v} [AddCommGroup Ω]
    (P₀ : SiteParity.Data C Z.simple Ω) (A₀ : L.Simple C) (e : Z.simple) (regime : Regime),
    A₀.Assembled → L.signs.Pattern regime → φ.val.val = A₀.param →
    P₀.target e = L.target → P₀.det A₀.param = P₀.character e →
    R.Below n → Φ.Separates → Function.Injective Φ.c →
    (∀ j, j ≠ e → Sources Y Q h φ M P₀ A₀ j) →
    (∀ j, j ≠ e → Detected Y Q h φ M j → SiteParity.Second P₀ A₀ e j regime) ∧
    (∀ b, b ≠ e → P₀.character b = P₀.character e →
      ∀ j, j ≠ e → j ≠ b → ¬ Detected Y Q h φ M j)

end Langlands.Stabilization.StandardModel
