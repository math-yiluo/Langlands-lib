import Langlands.TraceFormula.UniformMatchedSmoothingAcrossLevels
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

private local instance scalarMatchedAffine (F : Type u) [Field F] (n : ℕ) :
    IsAffine (cyclicBaseGroup F n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)
private local instance scalarMatchedSmooth (F : Type u) [Field F] (n : ℕ) :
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

omit [NumberField K] [NumberField L] in
/-- The actual cyclic Weil group is connected reductive over the base field. -/
theorem cyclicWeilGroup_isConnectedReductive [Algebra.IsSeparable K L] : IsConnectedReductive W := by
  have hF := isConnectedReductive_generalLinear K (Fin (r + 1))
  have hL := connectedReductiveFieldExtensionStatement K L G hF
  exact AffineWeil.isConnectedReductive_restriction K L (AffineWeil.unitBaseChange K L G) hL

omit [NumberField K] [NumberField L] in
/-- Restriction of rational characters to the diagonal scalar torus of the Weil group is
injective. -/
theorem weilScalarCharacter_injective [Algebra.IsSeparable K L] :
    Function.Injective (characterRestrict zE) := by
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  exact characterRestrict_injective_of_centralSplitTorusCharacter centralSplitTorusCharacter
    (cyclicWeilGroup_isConnectedReductive K L r) (weilGeneralLinearScalarTorus K L r).1

omit [NumberField K] [NumberField L] in
/-- Restriction of rational characters to the diagonal scalar torus has finite-index image. -/
theorem weilScalarCharacter_finiteIndex [Algebra.IsSeparable K L] :
    (characterRestrict zE).range.FiniteIndex := by
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  exact (weilGeneralLinearScalarTorus K L r).1.finiteIndex_range_characterRestrict
    (cyclicWeilGroup_isConnectedReductive K L r)

private local instance scalarWeilCharacterIndex : (characterRestrict zE).range.FiniteIndex :=
  weilScalarCharacter_finiteIndex K L r
private local instance scalarBaseCharacterIndex : (characterRestrict zF).range.FiniteIndex :=
  scalarCharacter_finiteIndex K r

set_option hygiene false in
local notation "hG₀" => isConnectedReductive_generalLinear K (Fin (r + 1))
set_option hygiene false in
local notation "hW₀" => cyclicWeilGroup_isConnectedReductive K L r
set_option hygiene false in
local notation "hGz" => scalar_isCentral K r

omit [NumberField L] in
private theorem scalarWeil_isCentral : IsCentral zE :=
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  (weilGeneralLinearScalarTorus K L r).1.1.2

private local instance scalarWeilAffine : IsAffine (W).X.left := by
  have := (hW₀).isAffineHom
  exact isAffine_of_isAffineHom (W).X.hom
private local instance scalarWeilFiniteType : LocallyOfFiniteType (W).X.hom := by
  have := (hW₀).smooth
  infer_instance
private local instance scalarBaseUnimodular :
    (Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant :=
  normOneHaarRightInvariant K G (hG₀).smooth (hG₀).connectedSpace
private local instance scalarWeilUnimodular :
    (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
  normOneHaarRightInvariant K W (hW₀).smooth (hW₀).connectedSpace

variable (s₀ : Finset (FinitePlace K)) (σ : L ≃ₐ[K] L) (m : ℕ)
  {μF : ∀ a : InfinitePlace K, Measure (GeneralLinear (r + 1) a.Completion)}
  (A : MatchedAdelicArchimedeanSmoothing K L (r + 1) σ m μF)

/-- The uniform comparison holds on the scalar quotients with a common finite starting level
and product-normalized finite Haar measures, conditional on the two geometric inputs. -/
def CyclicScalarMatchedSmoothingTraceStatement : Prop := by
  exact GeneralLinearBaseChangeGlobalMatchingStatement.{u} →
    GeneralLinearBaseChangeBasePlaceTraceComparisonStatement.{u} →
    IsCyclicAlgebra σ (m + 1) → (∀ a, (μF a).IsHaarMeasure) →
    ∃ (s : Finset (FinitePlace K)), s₀ ⊆ s ∧
    ∃ H : CyclicLocalHaarData K L (r + 1),
      (∀ p : FinitePlace K, H.base (.inr p) = finiteIntegralHaar K (r + 1) p ∧
        H.upper (.inr p) = finiteWeilProductHaar K L (r + 1) p) ∧
      (∀ a : InfinitePlace K, H.base (.inl a) = μF a ∧ H.upper (.inl a) = A.μE a) ∧
      let Θ := adelicAut K (unitGaloisAut K L G σ)
      let Γ := positiveRationalSubgroup K W Z zE
      let μQ := positiveRationalQuotientHaarMeasure K W Z zE
      ∃ (hΘ : ∀ x, Θ x ∈ Γ ↔ x ∈ Γ)
        (hΘμ : MeasurePreserving (quotientAutomorphism Γ Θ hΘ).symm μQ μQ),
      let J := twistOperator Γ Θ hΘ μQ hΘμ
      ∃ c : ℝ, 0 < c ∧ ∀ (t : Finset (FinitePlace K)), s ⊆ t →
        ∀ (k : ℕ) (P : CyclicMatchedFiniteTests K L r σ (m + 1) H t),
          let f : AdelicGroupPoints K G → ℂ := fun x =>
            test K (r + 1) t (archimedeanTensorTest K (r + 1) (A.lower (k + 1))) P.lower
              (GeneralLinearGroupPoints.adelicHomeomorph K (r + 1) x)
          let φ : AdelicGroupPoints K W → ℂ := fun x =>
            test L (r + 1) (numberFieldExceptionalPreimage (L := L) t)
              (archimedeanTensorTest L (r + 1) (A.upper (k + 1))) P.upper (cyclicWeilAdelicHomeomorph K L r x)
          ∃ (hφ : Integrable φ Measure.haar) (hf : Integrable f Measure.haar),
            let hiF := scalarCharacter_injective K r
            let hiE := weilScalarCharacter_injective K L r
            let hcE := scalarWeil_isCentral K L r
            let RW := haarQuotientL2IntegratedAction K W Z zE hiE PUnit zIso hcE Measure.haar φ hφ
            let RG := haarQuotientL2IntegratedAction K G Z zF hiF PUnit zIso hGz Measure.haar f hf
            IsTraceClass RW ∧ IsTraceClass RG ∧
              (∀ x, RW x ∈ fullAEL2CuspidalSubmodule K W parabolicDynamic hW₀ Z zE hiE PUnit zIso hcE) ∧
              (∀ x, RG x ∈ fullAEL2CuspidalSubmodule K G parabolicDynamic hG₀ Z zF hiF PUnit zIso hGz) ∧
              operatorTrace (RW ∘L J) = (c : ℂ) * operatorTrace RG

set_option allowUnsafeReducibility true in
attribute [local irreducible] AffineWeil.groupScheme in
theorem cyclicScalarMatchedSmoothingTrace : CyclicScalarMatchedSmoothingTraceStatement K L r s₀ σ m A := by
  intro hGM hTF hσ hμF
  let : IsAffine (W).X.left := scalarWeilAffine K L r
  let : LocallyOfFiniteType (W).X.hom := scalarWeilFiniteType K L r
  let : (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant := scalarWeilUnimodular K L r
  let : (characterRestrict zE).range.FiniteIndex := scalarWeilCharacterIndex K L r
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  let hS := weilGeneralLinearScalarTorus K L r
  let hiF := scalarCharacter_injective K r
  let hiE := weilScalarCharacter_injective K L r
  let hcE := scalarWeil_isCentral K L r
  let τ := unitGaloisAut K L G σ
  have hfix : zE ≫ τ.asIso.hom = zE := hS.2 σ
  obtain ⟨s, hs₀, hunit⟩ := unramifiedUnitConcordanceLevel K L r σ (m + 1) hσ s₀
  obtain ⟨H, hInf, hFin⟩ := cyclicTraceLocalHaar K L (r + 1) μF A.μE hμF A.μE_isHaar
  have hvol : CyclicFiniteHaarNormalization K L r H := by
    intro v
    rw [(hFin v).1, (hFin v).2]
    exact ⟨finiteIntegralHaar_self K (r + 1) v, finiteWeilProductHaar_self K L (r + 1) v⟩
  obtain ⟨hΘ, hΘμ, -⟩ := positiveQuotientTwistedTraceComparison K W Z zE hiE PUnit zIso hcE
    τ (isOfFinOrder_unitGaloisAut K L G σ) hfix
  refine ⟨s, hs₀, H, hFin, hInf, hΘ, hΘμ, ?_⟩
  exact @uniformMatchedSmoothingAcrossLevels K L _ _ _ _ _ _ r s σ m μF A H
    hGM hTF hσ hunit hvol hInf parabolicDynamic hG₀ hW₀ Z zF hiF _ zE hiE _ PUnit _ zIso hGz hcE
    _ _ rfl hfix hΘ hΘμ

end Langlands.TraceFormula
