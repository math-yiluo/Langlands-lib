import Langlands.TraceFormula.GeneralLinearSimpleTraceFormulaProof
import Langlands.TraceFormula.GeneralLinearSimpleTwistedTraceFormulaProof
import Langlands.TraceFormula.GeneralLinearWeilAdelicTwistProof
import Langlands.TraceFormula.SingleOrbitSimpleTwistedTrace
import Langlands.TraceFormula.UniformConcordantConvolutionTrace

/-! # Cuspidal traces of convolutions with a single rational orbit -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported ENNReal

namespace Langlands.TraceFormula

open Langlands.Global AdelicGroupPoints PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions Langlands.QuotientIntegration
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.JacquetLanglands
open Langlands.BaseChange Langlands.Hecke AdelicGroupAutomorphism

private local instance (K : Type u) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type u) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)

set_option hygiene false in
local notation "Wₙ" => weilGroup K L GLₙ

set_option maxRecDepth 4000
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- The trace on ordinary cuspidal `L²` of an eligible convolution is its isolated rational
geometric term. Nonvanishing of the orbital value also gives finiteness of the covolume. -/
def GeneralLinearSingleOrbitCuspidalTraceStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (n : ℕ)
    (hPD : ParabolicDynamicStatement.{u}) (hG : IsConnectedReductive GLₙ)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ GLₙ)
    (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
    (hc : IsCentral i) [(Measure.haar : Measure (normOneSubgroup K GLₙ)).IsMulRightInvariant],
    let m : Measure (AdelicGroupPoints K GLₙ) := Measure.haar
    ∀ f₁ f₂ : C_c(AdelicGroupPoints K GLₙ, ℂ),
    let C := fullAEL2CuspidalIntegratedAction K GLₙ hPD hG T i hi I e hc m
    (∀ h : Integrable f₁ m, IsHilbertSchmidt (C f₁ h)) →
    (∀ h : Integrable f₂ m, IsHilbertSchmidt (C f₂ h)) →
    (∀ (P : ProperRationalParabolic GLₙ) (x y : AdelicGroupPoints K GLₙ),
      ∫ a, f₂ (x * (a : AdelicGroupPoints K GLₙ) * y)
        ∂properParabolicHaarMeasure K GLₙ hPD hG P = 0) →
    let f := convolutionIntegral m f₁ f₂
    ∀ v : FinitePlace K,
    (∀ g ∈ tsupport f, IsRegularElliptic (FiniteAdelicGL.localProjection K n v
      (AdelicGL.finite K n (GeneralLinearGroupPoints.adelicHomeomorph K n g)))) →
    let H := normOneSubgroup K GLₙ
    let R := rationalNormOneSubgroup K GLₙ
    let θ := MonoidHom.id H
    let fOne := normOnePositiveAverage K GLₙ T i
      (normalizedPositiveHaarMeasure K GLₙ T i hi I e hc) f
    ∀ (r : R) (d : TwistedGeometricMeasures R θ (r : H) Measure.haar),
    (∀ q : R, (∃ x : H, fOne (x⁻¹ * (q : H) * x) ≠ 0) →
      IsTwistedConjugate R θ (q : H) (r : H)) →
    (d.orbitalValue fOne ≠ 0 → d.rational Set.univ ≠ ⊤) ∧
    ∀ hf : Integrable f m, operatorTrace (C f hf) = d.term fOne

/-- The trace of the compressed twisted convolution on Weil cuspidal `L²` is its isolated
rational twisted geometric term. The twist acts on the actual positive rational quotient. -/
def GeneralLinearSingleOrbitCuspidalTwistedTraceStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (L : Type u) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (σ : L ≃ₐ[K] L) (l : ℕ), IsCyclicAlgebra σ l →
    ∀ (n : ℕ) (hPD : ParabolicDynamicStatement.{u}) (hW : IsConnectedReductive Wₙ)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ Wₙ)
    (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
    (hc : IsCentral i) [(Measure.haar : Measure (normOneSubgroup K Wₙ)).IsMulRightInvariant],
    let τ := unitGaloisAut K L GLₙ σ
    i ≫ τ.asIso.hom = i →
    let H := normOneSubgroup K Wₙ
    let R := rationalNormOneSubgroup K Wₙ
    let m : Measure (AdelicGroupPoints K Wₙ) := Measure.haar
    let Θ := adelicAut K τ
    let θ := normOneAut K τ
    let Γ := positiveRationalSubgroup K Wₙ T i
    let μQ := positiveRationalQuotientHaarMeasure K Wₙ T i
    let S := fullAEL2CuspidalSubmodule K Wₙ hPD hW T i hi I e hc
    let Φ : AdelicGroupPoints K Wₙ → AdelicGL L n := fun g =>
      GeneralLinearGroupPoints.adelicHomeomorph L n
        (AdelicGroupPoints.map L (AffineWeil.unitBaseChange K L GLₙ)
          (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of L))
          (GroupScheme.GeneralLinear.baseChangeIso (Fin n) (Spec.algebraMap K L)).hom
          (AdelicGaloisUnit.weilAdelicEquiv K L GLₙ g))
    let N : AdelicGroupPoints K Wₙ → AdelicGroupPoints K Wₙ := fun g =>
      ((List.range l).map fun k => adelicAut K (τ ^ k) g).prod
    ∀ f₁ f₂ : C_c(AdelicGroupPoints K Wₙ, ℂ),
    let C := fullAEL2CuspidalIntegratedAction K Wₙ hPD hW T i hi I e hc m
    (∀ h : Integrable f₁ m, IsHilbertSchmidt (C f₁ h)) →
    (∀ h : Integrable f₂ m, IsHilbertSchmidt (C f₂ h)) →
    (∀ (P : ProperRationalParabolic Wₙ) (x y : AdelicGroupPoints K Wₙ),
      ∫ a, f₂ (x * (a : AdelicGroupPoints K Wₙ) * y)
        ∂properParabolicHaarMeasure K Wₙ hPD hW P = 0) →
    let f := convolutionIntegral m f₁ f₂
    ∀ w : FinitePlace L,
    (∀ g ∈ tsupport f, IsRegularElliptic (FiniteAdelicGL.localProjection L n w
      (AdelicGL.finite L n (Φ (N g))))) →
    let fOne := normOnePositiveAverage K Wₙ T i
      (normalizedPositiveHaarMeasure K Wₙ T i hi I e hc) f
    ∀ (r : R) (d : TwistedGeometricMeasures R θ.toMonoidHom (r : H) Measure.haar),
    (∀ q : R, (∃ x : H, fOne (x⁻¹ * (q : H) * θ x) ≠ 0) →
      IsTwistedConjugate R θ (q : H) (r : H)) →
    (d.orbitalValue fOne ≠ 0 → d.rational Set.univ ≠ ⊤) ∧
    ∀ (hΘ : ∀ x, Θ x ∈ Γ ↔ x ∈ Γ)
      (hΘμ : MeasurePreserving (quotientAutomorphism Γ Θ hΘ).symm μQ μQ)
      (hf : Integrable f m),
      let J := twistOperator Γ Θ hΘ μQ hΘμ
      let X := haarQuotientL2IntegratedAction K Wₙ T i hi I e hc m f hf
      operatorTrace ((S).orthogonalProjectionOnto ∘L (X ∘L J) ∘L (S).subtypeL) =
        d.term fOne

theorem generalLinearSingleOrbitCuspidalTrace : GeneralLinearSingleOrbitCuspidalTraceStatement.{u} := by
  intro K _ _ n hPD hG T i hi _ I _ e hc _ m f₁ f₂ C hHS₁ hHS₂ hVan f v hEll H R θ fOne
    r d hIso
  have hSingle := generalLinearSingleOrbitTrace generalLinearSimpleTraceFormula K n hPD hG
    T i hi I e hc f₁ f₂ hHS₁ hHS₂ hVan v hEll r d hIso
  obtain ⟨h, hClass, hFinite, hTerm⟩ := hSingle
  refine ⟨hFinite, fun hf => ?_⟩
  have hC := cuspidalIntegratedTraceOfConvolution K GLₙ hPD hG T i hi I e hc f₁ f₂ h
    hVan hClass
  exact hC.trans hTerm

private abbrev weilCompression (K L : Type u) [Field K] [NumberField K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (n : ℕ) :=
  cuspidalCompressionTraceOfConvolution K Wₙ

attribute [local irreducible] Global.AdelicGroupPoints.normOneSubgroup
  Global.AdelicGroupPoints.rationalNormOneSubgroup
  AdelicGroupAutomorphism.normOneAut AdelicGroupAutomorphism.unitGaloisAut twistedCentralizer
  GroupScheme.AffineWeil.corepresentableBy GroupScheme.AffineWeil.tensorFunctor
  Global.AdelicGroupPoints.topologicalSpace

set_option allowUnsafeReducibility true in
attribute [local irreducible] AdelicGroupAutomorphism.weilGroup AffineWeil.groupScheme
  AffineWeil.unitBaseChange Corepresented.groupScheme

set_option maxHeartbeats 6500000 in
theorem generalLinearSingleOrbitCuspidalTwistedTrace :
    GeneralLinearSingleOrbitCuspidalTwistedTraceStatement.{u} := by
  intro K _ _ L _ _ _ _ σ l hcyc n hPD hW T i hi hIndex I hI e hc hHaar τ hFix
    H R m Θ θ Γ μQ S Φ N f₁ f₂ C hHS₁ hHS₂ hVan f w hEll fOne r d hIso
  have hSingle := generalLinearSingleOrbitTwistedTrace generalLinearSimpleTwistedTraceFormula
    generalLinearWeilAdelicTwist K L σ l hcyc n
  have hAtGroup := @hSingle hPD hW T i hi hIndex I hI e hc hHaar hFix
  have hAtTests := hAtGroup f₁ f₂
  dsimp only [f, m, Φ, N, τ] at hEll
  unfold convolutionIntegral at hEll
  dsimp only [fOne, normOnePositiveAverage, f, convolutionIntegral, m, θ, τ, R, H] at hIso
  with_reducible
    have hAtPlace := hAtTests hHS₁ hHS₂ hVan w hEll
  with_reducible
    obtain ⟨hΘ₀, hΘμ₀, h, hClass, hFinite, hTerm⟩ := hAtPlace r d hIso
  refine ⟨hFinite, ?_⟩
  intro hΘ hΘμ hf J X
  have hC := @weilCompression K L _ _ _ _ _ n hPD hW T i hi hIndex I hI e hc hHaar
    f₁ f₂ h hVan hClass J
  exact hC.trans hTerm

end Langlands.TraceFormula
