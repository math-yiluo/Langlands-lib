import Langlands.TraceFormula.AdelicConvolutionSmoothingMoments
import Langlands.TraceFormula.SingleOrbitCuspidalConvolutionTrace

/-! # Geometric terms of cuspidal smoothing moments with one rational orbit -/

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

private local instance (K : Type u) [Field K] [NumberField K]
    (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] : MeasurableSpace (FiniteAdelicGroupPoints K G) := borel _

private local instance (K : Type u) [Field K] [NumberField K]
    (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] : BorelSpace (FiniteAdelicGroupPoints K G) := ⟨rfl⟩

/-- An ordinary smoothing moment equals the isolated geometric term of its tensor. -/
def GeneralLinearSingleOrbitSmoothingTraceStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (n : ℕ)
    (hPD : ParabolicDynamicStatement.{u}) (hG : IsConnectedReductive GLₙ)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ GLₙ)
    (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
    (hc : IsCentral i) [(Measure.haar : Measure (normOneSubgroup K GLₙ)).IsMulRightInvariant],
    let m : Measure (AdelicGroupPoints K GLₙ) := Measure.haar
    ∀ (mInf : Measure (InfiniteAdelicGroupPoints K GLₙ)) [mInf.IsHaarMeasure]
      (mFin : Measure (FiniteAdelicGroupPoints K GLₙ)) [mFin.IsHaarMeasure]
      (hProd : MeasurePreserving (AdelicGroupPoints.split K GLₙ).symm (mInf.prod mFin) m)
      (a : InfiniteAdelicGroupPoints K GLₙ → ℂ) (ha : Continuous a) (hs : HasCompactSupport a)
      (V : OpenSubgroup (FiniteAdelicGroupPoints K GLₙ))
      (hV : IsCompact (V : Set (FiniteAdelicGroupPoints K GLₙ)))
      (g : HeckeAlgebra mFin),
    (∀ x : V, ∀ y, g ((x : FiniteAdelicGroupPoints K GLₙ) * y) = g y) →
    (∀ x : V, ∀ y, g (y * (x : FiniteAdelicGroupPoints K GLₙ)) = g y) →
    let q := HeckeAlgebra.normalizedIndicator mFin V hV
    let B := adelicSmoothingAction K GLₙ mInf mFin m hProd ha hs hPD hG
      T i hi I e hc
    let Tlevel := B q 0
    IsTraceClass Tlevel →
    ∀ k : ℕ,
    (∀ (P : ProperRationalParabolic GLₙ) (x y : AdelicGroupPoints K GLₙ),
      ∫ b, adelicSmoothingWeight K GLₙ mInf a g k (x * (b : AdelicGroupPoints K GLₙ) * y)
        ∂properParabolicHaarMeasure K GLₙ hPD hG P = 0) →
    let f := adelicSmoothingWeight K GLₙ mInf a g (k + 1)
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
    operatorTrace (B g 0 * Tlevel ^ (k + 1)) = d.term fOne

/-- A twisted smoothing moment equals the isolated geometric term of its tensor. -/
def GeneralLinearSingleOrbitTwistedSmoothingTraceStatement : Prop :=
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
    ∀ (mInf : Measure (InfiniteAdelicGroupPoints K Wₙ)) [mInf.IsHaarMeasure]
      (mFin : Measure (FiniteAdelicGroupPoints K Wₙ)) [mFin.IsHaarMeasure]
      (hProd : MeasurePreserving (AdelicGroupPoints.split K Wₙ).symm (mInf.prod mFin) m)
      (a : InfiniteAdelicGroupPoints K Wₙ → ℂ) (ha : Continuous a) (hs : HasCompactSupport a)
      (V : OpenSubgroup (FiniteAdelicGroupPoints K Wₙ))
      (hV : IsCompact (V : Set (FiniteAdelicGroupPoints K Wₙ)))
      (g : HeckeAlgebra mFin),
    (∀ x : V, ∀ y, g ((x : FiniteAdelicGroupPoints K Wₙ) * y) = g y) →
    (∀ x : V, ∀ y, g (y * (x : FiniteAdelicGroupPoints K Wₙ)) = g y) →
    let q := HeckeAlgebra.normalizedIndicator mFin V hV
    let B := adelicSmoothingAction K Wₙ mInf mFin m hProd ha hs hPD hW
      T i hi I e hc
    let Tlevel := B q 0
    IsTraceClass Tlevel →
    ∀ (hΘ : ∀ x, Θ x ∈ Γ ↔ x ∈ Γ)
      (hΘμ : MeasurePreserving (quotientAutomorphism Γ Θ hΘ).symm μQ μQ),
    MeasurePreserving Θ m m →
    (∀ x, adelicSmoothingWeight K Wₙ mInf a q 0 (Θ x) =
      adelicSmoothingWeight K Wₙ mInf a q 0 x) →
    let J := twistOperator Γ Θ hΘ μQ hΘμ
    let Q := quotientL2SmoothingAction K Wₙ mInf mFin m hProd ha hs T i hi I e hc
    ∀ k : ℕ,
    (∀ (P : ProperRationalParabolic Wₙ) (x y : AdelicGroupPoints K Wₙ),
      ∫ b, adelicSmoothingWeight K Wₙ mInf a g k (x * (b : AdelicGroupPoints K Wₙ) * y)
        ∂properParabolicHaarMeasure K Wₙ hPD hW P = 0) →
    let f := adelicSmoothingWeight K Wₙ mInf a g (k + 1)
    ∀ w : FinitePlace L,
    (∀ g ∈ tsupport f, IsRegularElliptic (FiniteAdelicGL.localProjection L n w
      (AdelicGL.finite L n (Φ (N g))))) →
    let fOne := normOnePositiveAverage K Wₙ T i
      (normalizedPositiveHaarMeasure K Wₙ T i hi I e hc) f
    ∀ (r : R) (d : TwistedGeometricMeasures R θ.toMonoidHom (r : H) Measure.haar),
    (∀ q : R, (∃ x : H, fOne (x⁻¹ * (q : H) * θ x) ≠ 0) →
      IsTwistedConjugate R θ (q : H) (r : H)) →
    (d.orbitalValue fOne ≠ 0 → d.rational Set.univ ≠ ⊤) ∧
    operatorTrace (((S).orthogonalProjectionOnto ∘L (Q g 0 ∘L J) ∘L (S).subtypeL) *
      Tlevel ^ (k + 1)) = d.term fOne

set_option maxHeartbeats 3000000 in
theorem generalLinearSingleOrbitSmoothingTrace : GeneralLinearSingleOrbitSmoothingTraceStatement.{u} := by
  intro K _ _ n hPD hG T i hi _ I _ e hc _ m mInf _ mFin _ hProd a ha hs V hV g
    hLeft hRight q B Tlevel hTC k hVan f v hEll H R θ fOne r d hIso
  let a₁ := adelicSmoothingCompactTest K GLₙ mInf mFin ha hs q 0
  let a₂ := adelicSmoothingCompactTest K GLₙ mInf mFin ha hs g k
  have hMom := adelicConvolutionSmoothingMoments K GLₙ mInf mFin m hProd ha hs hPD hG
    T i hi I e hc V hV g
  unfold AdelicConvolutionSmoothingMomentsStatement at hMom
  obtain ⟨hHS₁, hHS₂, hf, hAction, _⟩ := hMom hLeft hRight hTC k
  have hConv : convolutionIntegral m a₁ a₂ = f :=
    adelicSmoothingConvolution K GLₙ mInf mFin ha hs m V hV g k hProd hLeft
  let average := normOnePositiveAverage K GLₙ T i
    (normalizedPositiveHaarMeasure K GLₙ T i hi I e hc)
  have hAverage : average (convolutionIntegral m a₁ a₂) = fOne := congrArg average hConv
  have hIso' : ∀ q₀ : R, (∃ x : H, average (convolutionIntegral m a₁ a₂)
      (x⁻¹ * (q₀ : H) * x) ≠ 0) → IsTwistedConjugate R θ (q₀ : H) (r : H) := by
    rw [hAverage]
    exact hIso
  have hSingle := generalLinearSingleOrbitCuspidalTrace K n hPD hG T i hi I e hc
    a₁ a₂ hHS₁ hHS₂ hVan v (hConv.symm ▸ hEll) r d hIso'
  refine ⟨?_, ?_⟩
  · exact hAverage ▸ hSingle.1
  · rw [hAction]
    exact (hSingle.2 hf).trans (congrArg d.term hAverage)

private abbrev weilSmoothingMoments (K L : Type u) [Field K] [NumberField K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (n : ℕ) := adelicConvolutionSmoothingMoments K Wₙ

private abbrev weilSmoothingConvolution (K L : Type u) [Field K] [NumberField K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (n : ℕ) := adelicSmoothingConvolution K Wₙ

private abbrev weilSmoothingCompactTest (K L : Type u) [Field K] [NumberField K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (n : ℕ) := adelicSmoothingCompactTest K Wₙ

private abbrev weilSmoothingCompactTest_apply (K L : Type u) [Field K] [NumberField K]
    [Field L] [Algebra K L] [FiniteDimensional K L] (n : ℕ) :=
  adelicSmoothingCompactTest_apply K Wₙ

private abbrev weilPositiveAverage (K L : Type u) [Field K] [NumberField K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (n : ℕ) :=
  normOnePositiveAverage K Wₙ

private abbrev weilNormalizedPositiveHaar (K L : Type u) [Field K] [NumberField K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (n : ℕ)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ Wₙ)
    (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
    (hc : IsCentral i) :=
  normalizedPositiveHaarMeasure K Wₙ T i hi I e hc

private abbrev commute_weilSmoothing (K L : Type u) [Field K] [NumberField K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (n : ℕ) :=
  commute_twistOperator_quotientL2SmoothingAction K Wₙ

attribute [local irreducible] Global.AdelicGroupPoints.normOneSubgroup
  Global.AdelicGroupPoints.rationalNormOneSubgroup
  AdelicGroupAutomorphism.normOneAut AdelicGroupAutomorphism.unitGaloisAut twistedCentralizer
  GroupScheme.AffineWeil.corepresentableBy GroupScheme.AffineWeil.tensorFunctor
  Global.AdelicGroupPoints.topologicalSpace

set_option allowUnsafeReducibility true in
attribute [local irreducible] AdelicGroupAutomorphism.weilGroup AffineWeil.groupScheme
  AffineWeil.unitBaseChange Corepresented.groupScheme

set_option maxHeartbeats 9000000 in
set_option synthInstance.maxHeartbeats 500000 in
theorem generalLinearSingleOrbitTwistedSmoothingTrace :
    GeneralLinearSingleOrbitTwistedSmoothingTraceStatement.{u} := by
  intro K _ _ L _ _ _ _ σ l hcyc n hPD hW T i hi hIndex I hI e hc hHaar τ hFix
    H R m Θ θ Γ μQ S Φ N mInf hInf mFin hFin hProd a ha hs V hV g hLeft hRight
    q B Tlevel hTC hΘ hΘμ hΘm hInv J Q k hVan f w hEll fOne r d hIso
  let a₁ := @weilSmoothingCompactTest K L _ _ _ _ _ n mInf hInf mFin a ha hs q 0
  let a₂ := @weilSmoothingCompactTest K L _ _ _ _ _ n mInf hInf mFin a ha hs g k
  have hMom := @weilSmoothingMoments K L _ _ _ _ _ n mInf hInf mFin hFin m hProd
      a ha hs hPD hW T i hi hIndex I hI e hc hHaar V hV g
  unfold AdelicConvolutionSmoothingMomentsStatement at hMom
  with_reducible
    obtain ⟨hHS₁, hHS₂, hf, _, hAction⟩ := hMom hLeft hRight hTC k
  have hConv : convolutionIntegral m a₁ a₂ = f :=
    @weilSmoothingConvolution K L _ _ _ _ _ n mInf hInf mFin a ha hs hFin
      m V hV g k hProd hLeft
  have hComm := @commute_weilSmoothing K L _ _ _ _ _ n mInf hInf mFin hFin m hProd
    a ha hs T i hi hIndex I hI e hc hHaar Θ hΘ hΘμ hΘm q 0 hInv
  have hSingle := generalLinearSingleOrbitCuspidalTwistedTrace K L σ l hcyc n
  have hAtGroup := @hSingle hPD hW T i hi hIndex I hI e hc hHaar hFix
  let average := @weilPositiveAverage K L _ _ _ _ _ n T i
    (@weilNormalizedPositiveHaar K L _ _ _ _ _ n T i hi hIndex I hI e hc)
  have hAverage : average (convolutionIntegral m a₁ a₂) = fOne := congrArg average hConv
  have hIso' : ∀ q₀ : R, (∃ x : H, average (convolutionIntegral m a₁ a₂)
      (x⁻¹ * (q₀ : H) * θ x) ≠ 0) → IsTwistedConjugate R θ (q₀ : H) (r : H) := by
    rw [hAverage]
    exact hIso
  have hApply := @weilSmoothingCompactTest_apply K L _ _ _ _ _ n mInf hInf mFin a ha hs g k
  have hAtTests := hAtGroup a₁ a₂ hHS₁ hHS₂
  with_reducible
    have hTerm := hAtTests (by
      intro P x y
      simpa only [a₂, weilSmoothingCompactTest, hApply] using hVan P x y)
      w (hConv.symm ▸ hEll) r d hIso'
  refine ⟨?_, ?_⟩
  · exact hAverage ▸ hTerm.1
  · rw [hAction J hComm, ← hAverage]
    exact hTerm.2 hΘ hΘμ hf

end Langlands.TraceFormula
