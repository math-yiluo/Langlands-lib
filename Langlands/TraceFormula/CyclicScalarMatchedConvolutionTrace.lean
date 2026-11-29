import Langlands.TraceFormula.CyclicScalarMatchedSmoothingTrace
import Langlands.TraceFormula.UniformMatchedConvolutionTrace
import Langlands.TraceFormula.CyclicTraceLocalHaar
import Langlands.TraceFormula.UnramifiedUnitConcordanceLevel
import Langlands.TraceFormula.WeilGeneralLinearScalarTorus
import Langlands.TraceFormula.PositiveQuotientTwistedTraceComparisonProof
import Langlands.GroupScheme.Reductive.AffineWeilConnectedReductive
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.Global.AdelicNormOneHaarRightInvariantProof

/-! # The matched adelic trace comparison on the scalar quotients -/

noncomputable section

universe u

open MeasureTheory AlgebraicGeometry CategoryTheory
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.BaseChange Langlands.QuotientIntegration
open Langlands.TraceFormula.AdelicGroupAutomorphism
open Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported CategoryTheory.MonObj Langlands.TraceFormula.PlaceCompletion

namespace Langlands.TraceFormula

open GlobalizationTensor WeilGeneralLinearCuspidalTransport

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 450000

private local instance convScalarMatchedAffine (F : Type u) [Field F] (n : ℕ) :
    IsAffine (cyclicBaseGroup F n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)
private local instance convScalarMatchedSmooth (F : Type u) [Field F] (n : ℕ) :
    Smooth (cyclicBaseGroup F n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)
private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    MeasurableSpace (GeneralLinear n R) := borel _
private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    BorelSpace (GeneralLinear n R) := ⟨rfl⟩

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (r : ℕ)

set_option hygiene false in
local notation "G" => cyclicBaseGroup K (r + 1)
set_option hygiene false in
local notation "W" => cyclicWeilGroup K L (r + 1)
set_option hygiene false in
local notation "Z" => Gm (Spec (CommRingCat.of K))
set_option hygiene false in
local notation "zF" => GroupScheme.GeneralLinear.scalarTorus (Fin (r + 1)) (CommRingCat.of K)
set_option hygiene false in
local notation "zE" => weilGeneralLinearScalarMap K L r
set_option hygiene false in
local notation "zIso" => splitTorus.gmIso (Spec (CommRingCat.of K))

private local instance convScalarWeilCharacterIndex : (characterRestrict zE).range.FiniteIndex :=
  weilScalarCharacter_finiteIndex K L r
private local instance convScalarBaseCharacterIndex : (characterRestrict zF).range.FiniteIndex :=
  scalarCharacter_finiteIndex K r

set_option hygiene false in
local notation "hG₀" => isConnectedReductive_generalLinear K (Fin (r + 1))
set_option hygiene false in
local notation "hW₀" => cyclicWeilGroup_isConnectedReductive K L r
set_option hygiene false in
local notation "hGz" => scalar_isCentral K r

omit [NumberField L] in
private theorem convWeilScalar_isCentral : IsCentral zE :=
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  (weilGeneralLinearScalarTorus K L r).1.1.2

private local instance convScalarWeilAffine : IsAffine (W).X.left := by
  have := (hW₀).isAffineHom
  exact isAffine_of_isAffineHom (W).X.hom
private local instance convScalarWeilFiniteType : LocallyOfFiniteType (W).X.hom := by
  have := (hW₀).smooth
  infer_instance
private local instance convScalarBaseUnimodular :
    (Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant :=
  normOneHaarRightInvariant K G (hG₀).smooth (hG₀).connectedSpace
private local instance convScalarWeilUnimodular :
    (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
  normOneHaarRightInvariant K W (hW₀).smooth (hW₀).connectedSpace

variable (s₀ : Finset (FinitePlace K)) (σ : L ≃ₐ[K] L) (l : ℕ)
  {mF : ∀ a : InfinitePlace K, Measure (GeneralLinear (r + 1) a.Completion)}
  {mL : ∀ w : InfinitePlace L, Measure (GeneralLinear (r + 1) w.Completion)}
  (A : MatchedAdelicArchimedeanConvolution K L (r + 1) σ l mF mL)

/-- The uniform comparison holds on the scalar quotients with a common finite starting level
and product-normalized finite Haar measures, conditional on the two geometric inputs. -/
def CyclicScalarMatchedConvolutionTraceStatement : Prop := by
  exact GeneralLinearBaseChangeGlobalMatchingStatement.{u} →
    GeneralLinearBaseChangeBasePlaceTraceComparisonStatement.{u} →
    IsCyclicAlgebra σ l → (∀ a, (mF a).IsHaarMeasure) → (∀ w, (mL w).IsHaarMeasure) →
    ∃ (s : Finset (FinitePlace K)), s₀ ⊆ s ∧
    ∃ H : CyclicLocalHaarData K L (r + 1),
      (∀ p : FinitePlace K, H.base (.inr p) = finiteIntegralHaar K (r + 1) p ∧
        H.upper (.inr p) = finiteWeilProductHaar K L (r + 1) p) ∧
      (∀ a : InfinitePlace K, H.base (.inl a) = mF a ∧ H.upper (.inl a) = A.mWeil a) ∧
      let Θ := adelicAut K (unitGaloisAut K L G σ)
      let Γ := positiveRationalSubgroup K W Z zE
      let μQ := positiveRationalQuotientHaarMeasure K W Z zE
      ∃ (hΘ : ∀ x, Θ x ∈ Γ ↔ x ∈ Γ)
        (hΘμ : MeasurePreserving (quotientAutomorphism Γ Θ hΘ).symm μQ μQ),
      let J := twistOperator Γ Θ hΘ μQ hΘμ
      ∃ c : ℝ, 0 < c ∧ ∀ (t : Finset (FinitePlace K)), s ⊆ t →
        ∀ P : CyclicMatchedFiniteTests K L r σ l H t,
          let f : AdelicGroupPoints K G → ℂ := fun x =>
            test K (r + 1) t (archimedeanTensorTest K (r + 1) (fun a => (A.lower a).value)) P.lower
              (GeneralLinearGroupPoints.adelicHomeomorph K (r + 1) x)
          let φ : AdelicGroupPoints K W → ℂ := fun x =>
            test L (r + 1) (numberFieldExceptionalPreimage (L := L) t)
              (archimedeanTensorTest L (r + 1) (fun w => (A.upper w).value)) P.upper (cyclicWeilAdelicHomeomorph K L r x)
          ∃ (hφ : Integrable φ Measure.haar) (hf : Integrable f Measure.haar),
            let hiF := scalarCharacter_injective K r
            let hiE := weilScalarCharacter_injective K L r
            let hcE := convWeilScalar_isCentral K L r
            let RW := haarQuotientL2IntegratedAction K W Z zE hiE PUnit zIso hcE Measure.haar φ hφ
            let RG := haarQuotientL2IntegratedAction K G Z zF hiF PUnit zIso hGz Measure.haar f hf
            IsTraceClass RW ∧ IsTraceClass RG ∧
              (∀ x, RW x ∈ fullAEL2CuspidalSubmodule K W parabolicDynamic hW₀ Z zE hiE PUnit zIso hcE) ∧
              (∀ x, RG x ∈ fullAEL2CuspidalSubmodule K G parabolicDynamic hG₀ Z zF hiF PUnit zIso hGz) ∧
              operatorTrace (RW ∘L J) = (c : ℂ) * operatorTrace RG

set_option allowUnsafeReducibility true in
attribute [local irreducible] AffineWeil.groupScheme in
theorem cyclicScalarMatchedConvolutionTrace : CyclicScalarMatchedConvolutionTraceStatement K L r s₀ σ l A := by
  intro hGM hTF hσ hmF hmL
  let : IsAffine (W).X.left := convScalarWeilAffine K L r
  let : LocallyOfFiniteType (W).X.hom := convScalarWeilFiniteType K L r
  let : (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant := convScalarWeilUnimodular K L r
  let : (characterRestrict zE).range.FiniteIndex := convScalarWeilCharacterIndex K L r
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  let hS := weilGeneralLinearScalarTorus K L r
  let hiF := scalarCharacter_injective K r
  let hiE := weilScalarCharacter_injective K L r
  let hcE := convWeilScalar_isCentral K L r
  let τ := unitGaloisAut K L G σ
  have hfix : zE ≫ τ.asIso.hom = zE := hS.2 σ
  obtain ⟨s, hs₀, hunit⟩ := unramifiedUnitConcordanceLevel K L r σ l hσ s₀
  obtain ⟨H, hInf, hFin⟩ := cyclicTraceLocalHaar K L (r + 1) mF A.mWeil hmF A.mWeil_haar
  have hvol : CyclicFiniteHaarNormalization K L r H := by
    intro v
    rw [(hFin v).1, (hFin v).2]
    exact ⟨finiteIntegralHaar_self K (r + 1) v, finiteWeilProductHaar_self K L (r + 1) v⟩
  obtain ⟨hΘ, hΘμ, -⟩ := positiveQuotientTwistedTraceComparison K W Z zE hiE PUnit zIso hcE
    τ (isOfFinOrder_unitGaloisAut K L G σ) hfix
  refine ⟨s, hs₀, H, hFin, hInf, hΘ, hΘμ, ?_⟩
  exact @uniformMatchedConvolutionAcrossLevels K L _ _ _ _ _ _ r s σ l mF mL A H
    hGM hTF hσ hunit hvol hInf hmL parabolicDynamic hG₀ hW₀ Z zF hiF _ zE hiE _ PUnit _ zIso hGz hcE
    _ _ rfl hfix hΘ hΘμ

end Langlands.TraceFormula
