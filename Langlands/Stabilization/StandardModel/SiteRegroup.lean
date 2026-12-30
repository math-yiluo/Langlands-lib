import Langlands.Endoscopy.Tempered.CriticalTraceStatement
import Langlands.Stabilization.StandardModel.FibreDescent
import Langlands.Stabilization.StandardModel.FibreSigns
import Langlands.Stabilization.StandardModel.LevelResolution

/-! # The two regroupings at a selected simple site -/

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
open CriticalTrace Endoscopy.Rigid.Global
universe r
namespace SiteRegroup

variable {F : Type} [Field F] [NumberField F] {Z : HeckeStage F} {σ : HeckeData.Symmetries F Z.G}
    {W : Type} [Group W] {L : MatrixLGroup W} {P : Type V₁} [Group P]
    {ψ : ParameterImage L P} {p : FinitePlace F} (X : ComponentForms ψ Z.D σ p)
    (T : Fibres X) (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{0,V₁,0})
    {O : Type} [Group O] (H : Subgroup O)

/-- The horizontal diagram, root factors and operator forms at one site. -/
structure Normalizer where
  N : Type
  M : Type
  [fn : Fintype N]
  [nn : Nonempty N]
  [fm : Fintype M]
  [nm : Nonempty M]
  diag : WeylRegrouping.Diagram (I := (X.terms hs ha).S) T.weyl N M
  lifts : WeylRegrouping.Lifts.{p₁,p₂} N
  classes : lifts.L ≃ (O ⧸ H)
  d : N → ℕ
  r₀ : N → ℂ
  ε : N → M → ℂ
  value : Z.D.symmetric σ → N → M → ℂ
  det : ∀ x w, d (diag.horizontal ⟨x,w⟩).1 = ((T.weyl x).action w - 1).det.natAbs
  compare : ∀ x w, ((T.weyl x).action w - 1).det ≠ 0 →
    let h := diag.horizontal ⟨x,w⟩
    FibreSigns.Levi (Z := Z) X T x w (r₀ h.1) (ε h.1 h.2) ∧ ∀ f, value f h.1 h.2 = T.op x w f

attribute [instance] Normalizer.fn Normalizer.nn Normalizer.fm Normalizer.nm

/-- One system of orbit representatives and signs for every test. -/
structure Orbits [TopologicalSpace W] where
  lifts : Type p₁
  [fl : Fintype lifts]
  classes : lifts ≃ (O ⧸ H)
  Y : Type p₂
  [fy : Fintype Y]
  B : Y → EndoscopicRegrouping.Orbit.{p₃} (X.terms hs ha).S
  e : EndoscopicRegrouping.Classes T.reps B
  ε : Y → ℂ
  value : Z.D.symmetric σ → Y → ℂ
  compare : ∀ y c, let t := e ⟨y,c⟩
    EndoscopicRegrouping.QuotientAt (B y)
      (cent X.barred.group ((X.barred.proj ψ.distinguished).val * t.2.val)) ∧
    FibreSigns.Datum.{0,V₁,r} (Z := Z) X ha t.2.val (ε y) ∧ ∀ f, value f y = T.endo t.1 t.2.val f

attribute [instance] Orbits.fl Orbits.fy

end SiteRegroup

/-- Match the two expansions at the same cofinal levels. Only one family
of matching transfers per test is required for the stable class formulas. -/
def SiteRegroupStatement : Prop :=
  LevelResolutionStatement.{p₁,p₂,p₃,0,0,0,0} → FibreSignsStatement.{0,V₁,r,p₂,p₃} →
  SpectralSignStatement.{0,V₁,0} → ParameterImageStatement.{0,V₁,0} →
  DatumClassStatement.{0,V₁} → DatumSignStatement.{0,V₁,0} →
  LocalSignRestrictionStatement.{0,V₁,0,0,r} → FixedSignStatement.{0,V₁,0,0} →
  TensorTypesStatement.{V₁} → TensorMultiplicityStatement.{V₁} → AdjointSpectrumStatement.{0,V₁} →
  EigenCopiesStatement.{0,V₁} → EndoscopicSignStatement.{0,V₁,0,V₁,0} →
  FibreDescentStatement.{0,V₁} → FixedTorusStatement →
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
    ∀ {R₀ : Type V₁} [Group R₀] {ψ : ParameterImage (datumLGroup (J.datum j.val)) R₀}
      {p : FinitePlace F} (L : ComponentForms ψ (P.system.Y j.val).D (J.σ j.val) p),
    let G := J.stage j
    let q := G.T.transfer.val
    let U := Z.properSystem Φ R h j t ht (Q.products j t ht) Y.expansions
    let _ := Z.affine j.val
    let _ := Z.finiteType j.val
    let a := Q.model j
    let H := outerStabilizer (J.datum j.val) ψ
    Algebraic (datumLGroup (J.datum j.val)).dual → CenterSemisimple (datumLGroup (J.datum j.val)) →
    ∀ W : Fibres L, (∀ x, FibreDescent.Operator (Z := G.X) L W x) →
      (∀ x, (W.reps x).Nonempty → Nonempty (FibreDescent.Endoscopic (Z := G.X) L W x)) →
    ∀ (A₀ : SiteRegroup.Normalizer.{V₁,p₁,p₂} (Z := G.X) L W hs ha H)
      (B₀ : SiteRegroup.Orbits.{V₁,p₁,p₂,p₃,r} (Z := G.X) L W hs ha H),
      let _ := A₀.fn
      let _ := A₀.fm
      let _ := B₀.fl
      let _ := B₀.fy
      (∀ f : J.system.Test j.val, ∃ᶠ V : Finset (FinitePlace F) in atTop,
        ∀ (hv : G.X.V ⊆ V) (fV : G.X.Level V), includeLevel fV = ⟨f.val, f.property.1⟩ →
        let δ := a.discrete.level V hv
        Nonempty (LevelResolution.Induced a.H δ (δ.fibre (q ∘ classOf) t c) fV
          A₀.lifts A₀.d A₀.r₀ A₀.ε (A₀.value f))) →
      (∀ f : J.system.Test j.val, ∃ g : U.B.Tests,
        (∀ e, (U.B.M e).Matches ⟨f.val, f.property.1⟩ (g e)) ∧
        Nonempty (LevelResolution.Transferred U.B U.C' (fun e => q ∘ (U.B.M e).T.transfer.val)
          c g (M j f) B₀.lifts B₀.B σ.constants B₀.ε (B₀.value f))) →
      (atExpansion.{B,V₁,p₁,p₂,p₃,r₁,u₁,v₁,w₁} Y Q h φ hs ha σ M).regroup j L

end Langlands.Stabilization.StandardModel
