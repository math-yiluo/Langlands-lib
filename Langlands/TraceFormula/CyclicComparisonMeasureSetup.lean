import Langlands.TraceFormula.WeilScalarSplitComponent
import Langlands.TraceFormula.CyclicAdelicTests
import Langlands.TraceFormula.WeilGeneralLinearCuspidalTransport
import Langlands.TraceFormula.PositiveQuotientTwistedTraceComparisonProof
import Langlands.Global.AdelicHaarUnimodularityProof
import Langlands.Global.AdelicNormOneHaarRightInvariantProof
import Langlands.Global.AdelicGroupPolish
import Langlands.Global.InfiniteAdelicModularCharacter
import Langlands.Analysis.Local.ProductHaarNormalization
import Langlands.Group.GL.LeviCentralQuotientMeasure

/-! # Scalar and Haar data for cyclic trace comparison -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.PositiveRealTorus Langlands.QuotientIntegration
open AdelicGroupAutomorphism

set_option autoImplicit false
set_option maxRecDepth 4200
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 310000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private local instance (K : Type u) [Field K] (n : ℕ) : IsAffine (cyclicBaseGroup K n).X.left :=
  GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type u) [Field K] (n : ℕ) : Smooth (cyclicBaseGroup K n).X.hom :=
  GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

private local instance (K : Type u) [Field K] [NumberField K]
    (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left] :
    MeasurableSpace (FiniteAdelicGroupPoints K G) := borel _
private local instance (K : Type u) [Field K] [NumberField K]
    (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left] :
    BorelSpace (FiniteAdelicGroupPoints K G) := ⟨rfl⟩

/-- Prescribing Haar measure on the infinite group determines a finite Haar
normalization compatible with the canonical full Haar measure. -/
theorem adelicComplementaryHaar (K : Type u) [Field K] [NumberField K]
    (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) (mInf : Measure (InfiniteAdelicGroupPoints K G)) [mInf.IsHaarMeasure] :
    ∃ mFin : Measure (FiniteAdelicGroupPoints K G), mFin.IsHaarMeasure ∧ mFin.IsMulRightInvariant ∧
      MeasurePreserving (AdelicGroupPoints.split K G).symm (mInf.prod mFin) Measure.haar := by
  let D := (AdelicGroupPoints.split K G).symm
  let m : Measure (AdelicGroupPoints K G) := Measure.haar
  obtain ⟨mFin, hHaar, _, hRight, hMap⟩ := productHaarNormalization D mInf m
    inferInstance inferInstance (adelicHaarUnimodularity.2 K G hG)
  exact ⟨mFin, hHaar, hRight, ⟨D.continuous.measurable, hMap⟩⟩

/-- The common scalar torus and the canonical Haar measures give the central
and twist data for the ordinary and Weil-restricted trace formulas. -/
def CyclicComparisonMeasureSetupStatement : Prop :=
  ∀ (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (σ : L ≃ₐ[K] L) (r : ℕ),
    let G := cyclicBaseGroup K (r + 1)
    let W := cyclicWeilGroup K L (r + 1)
    let T := Gm (Spec (CommRingCat.of K))
    let iG := GeneralLinear.scalarTorus (Fin (r + 1)) (CommRingCat.of K)
    let iW := weilScalarTorus K L r
    let τ := unitGaloisAut K L G σ
    let Θ := adelicAut K τ
    let Γ := positiveRationalSubgroup K W T iW
    let mQ := positiveRationalQuotientHaarMeasure K W T iW
    IsConnectedReductive G ∧ IsConnectedReductive W ∧
    IsCentral iG ∧ IsCentral iW ∧
    Function.Injective (characterRestrict iG) ∧ Function.Injective (characterRestrict iW) ∧
    (characterRestrict iG).range.FiniteIndex ∧ (characterRestrict iW).range.FiniteIndex ∧
    iW = iG ≫ AffineWeil.unit K L G ∧ iW ≫ τ.asIso.hom = iW ∧
    (Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant ∧
    (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant ∧
    (Measure.haar : Measure (AdelicGroupPoints K G)).IsInvInvariant ∧
    (Measure.haar : Measure (AdelicGroupPoints K W)).IsInvInvariant ∧
    MeasurePreserving Θ Measure.haar Measure.haar ∧
    ∃ hΘ : ∀ x, Θ x ∈ Γ ↔ x ∈ Γ,
      MeasurePreserving (quotientAutomorphism Γ Θ hΘ).symm mQ mQ

theorem cyclicComparisonMeasureSetup : CyclicComparisonMeasureSetupStatement.{u} := by
  intro K L _ _ _ _ _ _ σ r G W T iG iW τ Θ Γ mQ
  let hG : IsConnectedReductive G := isConnectedReductive_generalLinear K (Fin (r + 1))
  obtain ⟨hW, hComponentW, hInjectiveW, hIndexW, hFix⟩ := weilScalarSplitComponent K L r
  have hCentralW : IsCentral iW := hComponentW.1.2
  have hCentralG : IsCentral iG := WeilGeneralLinearCuspidalTransport.scalar_isCentral K r
  have hInjectiveG : Function.Injective (characterRestrict iG) :=
    WeilGeneralLinearCuspidalTransport.scalarCharacter_injective K r
  have hIndexG : (characterRestrict iG).range.FiniteIndex :=
    WeilGeneralLinearCuspidalTransport.scalarCharacter_finiteIndex K r
  let : (characterRestrict iW).range.FiniteIndex := hIndexW
  let hNormG : (Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant :=
    normOneHaarRightInvariant K G hG.smooth hG.connectedSpace
  let hNormW : (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
    normOneHaarRightInvariant K W hW.smooth hW.connectedSpace
  let : (Measure.haar : Measure (AdelicGroupPoints K G)).IsMulRightInvariant :=
    adelicHaarUnimodularity.2 K G hG
  let : (Measure.haar : Measure (AdelicGroupPoints K W)).IsMulRightInvariant :=
    adelicHaarUnimodularity.2 K W hW
  have hInvG := Langlands.isInvInvariant_of_isMulRightInvariant (Measure.haar : Measure (AdelicGroupPoints K G))
  have hInvW := Langlands.isInvInvariant_of_isMulRightInvariant (Measure.haar : Measure (AdelicGroupPoints K W))
  have hPeriod : IsOfFinOrder τ := isOfFinOrder_unitGaloisAut K L G σ
  have hFixed : iW ≫ τ.asIso.hom = iW := hFix σ
  obtain ⟨m, hNonzero, hIter⟩ := adelicAut_isOfFinOrder_iterate K τ hPeriod
  have hTwistHaar : MeasurePreserving Θ Measure.haar Measure.haar :=
    QuotientIntegration.measurePreserving_of_iterate Θ hNonzero hIter Measure.haar
  let : (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant := hNormW
  obtain ⟨hΘ, hQuotient, _⟩ := positiveQuotientTwistedTraceComparison K W T iW
    hInjectiveW PUnit (splitTorus.gmIso _) hCentralW τ hPeriod hFixed
  exact ⟨hG, hW, hCentralG, hCentralW, hInjectiveG, hInjectiveW, hIndexG, hIndexW, rfl, hFixed,
    hNormG, hNormW, hInvG, hInvW, hTwistHaar, hΘ, hQuotient⟩

end Langlands.TraceFormula
