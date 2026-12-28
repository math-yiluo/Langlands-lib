import Langlands.Stabilization.Global.HeckeFromMWParameters
import Langlands.Stabilization.StandardModel.LevelComparison
import Langlands.Stabilization.StandardModel.OuterStabilizer

/-! # Proper terms at the remaining simple data -/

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
open Coefficient FibreComparison LevelComparison HeckeDiagram
universe B V₁ p₁ p₂ p₃ r₁ u₁ v₁ w₁
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000

/-- The terms which can detect a simple site are the inducing selections,
the symmetric proper transfers and the principal prediction. It suffices to
regroup at detected sites and intertwine on components of nonzero weight. -/
def OtherSitesStatement : Prop :=
  HeckeLevelsStatement → LevelComparison.Ordinary.{p₁,p₂,p₃,0,0,0,0,V₁,0} →
  FibreComparison.Single → SigmaApplicationStatement.{0,V₁} →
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
    (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{0,V₁,0}) (σ : SigmaStatement),
    let J := Z.family Φ h Y.W'
    let t := Φ.t φ
    let c := Φ.c φ
    let ht := Φ.t_nonneg φ
    ∀ (M : ∀ j : J.simple, J.system.Test j.val →ₗ[ℂ] ℂ) (j : J.simple),
    let G := J.stage j
    let q := G.T.transfer.val
    let U := Z.properSystem Φ R h j t ht (Q.products j t ht) Y.expansions
    let _ := Z.affine j.val
    let _ := Z.finiteType j.val
    let a := Q.model j
    let value := fun (g : U.B.Tests) e =>
      (U.B.Y e).component (q ∘ (U.B.M e).T.transfer.val) (U.C' e) c (g e)
    let detected := (∃ (V : Finset (FinitePlace F)) (hv : G.X.V ⊆ V),
      let δ := a.discrete.level V hv
      ∃ z ∈ δ.fibre (q ∘ classOf) t c, ∃ k : a.H.family.Pair,
        ((selected (δ.label z) G.X.U.K V a.H.B (a.H.terms V)).selected k.1).Nonempty) ∨
      (∃ e, ∃ g : (U.B.Y e).D.space, g.val ∈ (U.B.Y e).D.symmetric (U.σ e) ∧
        (U.B.Y e).component (q ∘ (U.B.M e).T.transfer.val) (U.C' e) c g ≠ 0) ∨ M j ≠ 0
    (detected → ∃ (R₀ : Type V₁) (_inst : Group R₀)
      (ψ : ParameterImage (datumLGroup (J.datum j.val)) R₀) (p : FinitePlace F)
      (L : ComponentForms ψ (P.system.Y j.val).D (J.σ j.val) p),
      (∀ x, i L σ x ≠ 0 → L.op hs x = L.endo hs (ψ.s * x)) ∧
      ∃ W : Fibres L, Descends L hs W ∧
        let H₀ := outerStabilizer (J.datum j.val) ψ
        let S₀ := (L.terms hs ha).S
        let sign := fun x : S₀ => (((L.terms hs ha).sign x : ℤ) : ℂ)
        (∀ f : J.system.Test j.val, ∃ᶠ V : Finset (FinitePlace F) in atTop,
          ∀ (hv : G.X.V ⊆ V) (fV : G.X.Level V), includeLevel fV = ⟨f.val, f.property.1⟩ →
          let δ := a.discrete.level V hv
          Nonempty (RegularAt.{p₁,p₂,0,0} a.H δ (δ.fibre (q ∘ classOf) t c) fV (I := S₀)
            W.weyl H₀.index 1 sign (fun x y => W.op x y f)) ∧
          ∀ g : ∀ e, (U.B.Y e).Level V,
            (∀ e, (U.B.M e).Matches (includeLevel fV) (includeLevel (g e))) →
            let val := value (fun e => includeLevel (g e))
            Nonempty (EllipticAt.{p₁,p₂,p₃,0} (insert none ((U.B.active V).image some))
              (fun e => e.elim 1 U.B.iota) (fun e => e.elim (M j f) val) (I := S₀)
              L.barred.group W.reps σ.constants H₀.index 1 (L.barred.proj ψ.distinguished).val
              ψ.s sign (fun x y => W.endo x y f)))) →
    ∀ f : J.system.Test j.val,
      ∃ (V : Finset (FinitePlace F)) (hv : G.X.V ⊆ V) (fV : G.X.Level V) (g : U.B.Tests),
        includeLevel fV = ⟨f.val, f.property.1⟩ ∧ U.B.Matching V fV g ∧
        let δ := a.discrete.level V hv
        a.H.remainder δ (δ.fibre (q ∘ classOf) t c) fV =
          (∑ e ∈ U.B.active V, U.B.iota e * value g e) + M j f

end Langlands.Stabilization.StandardModel
