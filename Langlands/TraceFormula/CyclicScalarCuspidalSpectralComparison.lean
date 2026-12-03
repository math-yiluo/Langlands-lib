import Langlands.TraceFormula.CyclicScalarMatchedConvolutionTrace
import Langlands.TraceFormula.WeilGeneralLinearCuspidalTwistPermutation
import Langlands.TraceFormula.GroupSchemeTwistedCuspidalSpectralExpansionProof
import Langlands.Automorphic.GeneralLinearFullAEL2CuspidalCompactnessProof

/-! # Ordinary and twisted cuspidal spectral sums for the matched scalar quotients -/

noncomputable section

open MeasureTheory AlgebraicGeometry CategoryTheory
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.Analysis
open Langlands.TraceFormula.AdelicGroupAutomorphism Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported CategoryTheory.MonObj

namespace Langlands.TraceFormula

open GlobalizationTensor WeilGeneralLinearCuspidalTransport

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 400000

private local instance scalarSpectralBaseAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (cyclicBaseGroup K n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance scalarSpectralBaseSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (cyclicBaseGroup K n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
private local instance scalarSpectralMatrixMeasurable {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _
private local instance scalarSpectralMatrixBorel {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : BorelSpace (GeneralLinear n R) := ⟨rfl⟩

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
set_option hygiene false in
local notation "hGF" => isConnectedReductive_generalLinear K (Fin (r + 1))
set_option hygiene false in
local notation "hGE" => cyclicWeilGroup_isConnectedReductive K L r

private local instance scalarSpectralBaseCharacterIndex : (characterRestrict zF).range.FiniteIndex :=
  scalarCharacter_finiteIndex K r
private local instance scalarSpectralWeilCharacterIndex : (characterRestrict zE).range.FiniteIndex :=
  weilScalarCharacter_finiteIndex K L r
private local instance scalarSpectralWeilAffine : IsAffine (W).X.left := by
  let : IsAffineHom (W).X.hom := (hGE).isAffineHom
  exact isAffine_of_isAffineHom (W).X.hom
private local instance scalarSpectralWeilFiniteType : LocallyOfFiniteType (W).X.hom := by
  let : Smooth (W).X.hom := (hGE).smooth
  infer_instance
private local instance scalarSpectralBaseUnimodular :
    (Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant :=
  normOneHaarRightInvariant K G (hGF).smooth (hGF).connectedSpace
private local instance scalarSpectralWeilUnimodular :
    (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
  normOneHaarRightInvariant K W (hGE).smooth (hGE).connectedSpace

omit [NumberField L] in
private theorem scalarSpectralWeilCentral : IsCentral zE :=
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  (weilGeneralLinearScalarTorus K L r).1.1.2

set_option hygiene false in
local notation "hiF" => scalarCharacter_injective K r
set_option hygiene false in
local notation "hiE" => weilScalarCharacter_injective K L r
set_option hygiene false in
local notation "hcF" => scalar_isCentral K r
set_option hygiene false in
local notation "hcE" => scalarSpectralWeilCentral K L r
set_option hygiene false in
local notation "SF" => fullAEL2CuspidalSubmodule K G parabolicDynamic hGF Z zF hiF PUnit zIso hcF
set_option hygiene false in
local notation "SE" => fullAEL2CuspidalSubmodule K W parabolicDynamic hGE Z zE hiE PUnit zIso hcE
set_option hygiene false in
local notation "πF" => fullAEL2CuspidalBoundedRightAction K G parabolicDynamic hGF Z zF hiF PUnit zIso hcF
set_option hygiene false in
local notation "πE" => fullAEL2CuspidalBoundedRightAction K W parabolicDynamic hGE Z zE hiE PUnit zIso hcE

variable (σ : L ≃ₐ[K] L)

set_option hygiene false in
local notation "α" => unitGaloisAut K L G σ
set_option hygiene false in
local notation "Θ" => adelicAut K α
set_option hygiene false in
local notation "Γ" => positiveRationalSubgroup K W Z zE
set_option hygiene false in
local notation "mQ" => positiveRationalQuotientHaarMeasure K W Z zE

/-- The ordinary and twisted cuspidal indices can be fixed before any test functions
are chosen. The upper twist sends each summand into its permuted summand. -/
structure CyclicScalarCuspidalSpectra where
  hΘ : ∀ x, Θ x ∈ Γ ↔ x ∈ Γ
  hΘμ : MeasurePreserving (quotientAutomorphism Γ Θ hΘ).symm mQ mQ
  ordinary : Set (Submodule ℂ SF)
  twisted : Set (Submodule ℂ SE)
  ordinary_irreducible : ∀ P ∈ ordinary, IsIrreducibleClosedSummand πF P
  twisted_irreducible : ∀ P ∈ twisted, IsIrreducibleClosedSummand πE P
  ordinary_complete : ∀ P : ordinary, CompleteSpace P.val
  twisted_complete : ∀ P : twisted, CompleteSpace P.val
  ordinary_sum : letI := ordinary_complete
    IsHilbertSum ℂ (fun P : ordinary => P.val) (fun P : ordinary => P.val.subtypeₗᵢ)
  twisted_sum : letI := twisted_complete
    IsHilbertSum ℂ (fun P : twisted => P.val) (fun P : twisted => P.val.subtypeₗᵢ)
  perm : twisted ≃ twisted
  perm_spec : ∀ (P : twisted) (x : SE), x ∈ P.val →
    ∃ y ∈ (perm P).val, (y : Lp ℂ 2 mQ) = twistOperator Γ Θ hΘ mQ hΘμ x.val

set_option allowUnsafeReducibility true in
attribute [local irreducible] AffineWeil.groupScheme in
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
theorem nonempty_cyclicScalarCuspidalSpectra : Nonempty (CyclicScalarCuspidalSpectra K L r σ) := by
  let hAffine : IsAffine (W).X.left := scalarSpectralWeilAffine K L r
  let hFiniteType : LocallyOfFiniteType (W).X.hom := scalarSpectralWeilFiniteType K L r
  let hIndex : (characterRestrict zE).range.FiniteIndex := scalarSpectralWeilCharacterIndex K L r
  let hUnimodular : (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
    scalarSpectralWeilUnimodular K L r
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  have hfix : zE ≫ (α).asIso.hom = zE := (weilGeneralLinearScalarTorus K L r).2 σ
  have hQuotient := @positiveQuotientTwistedTraceComparison.{u} K _ _ W hAffine hFiniteType
    Z zE hiE hIndex PUnit inferInstance zIso hcE hUnimodular
    α (isOfFinOrder_unitGaloisAut K L G σ) hfix
  obtain ⟨hΘ, hΘμ, -⟩ := hQuotient
  obtain ⟨AF, hAF, hSF, -⟩ := groupSchemeFullAEL2CuspidalDecomposition K G parabolicDynamic hGF
    Z zF hiF PUnit zIso hcF
    (generalLinearFullAEL2CuspidalCompactness K (r + 1) parabolicDynamic hGF Z zF hiF PUnit zIso hcF)
  have hMap (x : AdelicGroupPoints K W) :
      Θ x = AdelicGroupPoints.map K W W (α).asIso.hom x := rfl
  have hPermutation := @weilGeneralLinearCuspidalTwistPermutation.{u} K _ _ L _ _ _ _ r
    parabolicDynamic hGE Z zE hiE hIndex PUnit inferInstance zIso hcE hUnimodular
    (α).asIso Θ hMap hΘ hΘμ
  obtain ⟨AE, hCE, τ, hAE, hSE, hτ⟩ := hPermutation
  let hCF : ∀ P : AF, CompleteSpace P.val := fun P => (hAF P.val P.2).2.1.completeSpace_coe
  with_reducible exact ⟨⟨hΘ, hΘμ, AF, AE, hAF, hAE, hCF, hCE, hSF, hSE, τ, hτ⟩⟩

variable (s₀ : Finset (FinitePlace K)) (l : ℕ)
  {mF : ∀ a : InfinitePlace K, Measure (GeneralLinear (r + 1) a.Completion)}
  {mL : ∀ w : InfinitePlace L, Measure (GeneralLinear (r + 1) w.Completion)}
  (A : MatchedAdelicArchimedeanConvolution K L (r + 1) σ l mF mL)
  (D : CyclicScalarCuspidalSpectra K L r σ)

set_option hygiene false in
local notation "RG" => haarQuotientL2IntegratedAction K G Z zF hiF PUnit zIso hcF Measure.haar
set_option hygiene false in
local notation "RW" => haarQuotientL2IntegratedAction K W Z zE hiE PUnit zIso hcE Measure.haar
set_option hygiene false in
local notation "J" => twistOperator Γ Θ D.hΘ mQ D.hΘμ

/-- The same positive geometric scalar compares the convergent ordinary
and fixed-index twisted cuspidal expansions at every enlarged finite level. -/
def CyclicScalarCuspidalSpectralComparisonStatement : Prop :=
  GeneralLinearBaseChangeGlobalMatchingStatement.{u} →
  GeneralLinearBaseChangeBasePlaceTraceComparisonStatement.{u} →
  IsCyclicAlgebra σ l → (∀ a, (mF a).IsHaarMeasure) → (∀ w, (mL w).IsHaarMeasure) →
  letI := D.ordinary_complete
  letI := D.twisted_complete
  ∃ (s : Finset (FinitePlace K)), s₀ ⊆ s ∧
  ∃ H : CyclicLocalHaarData K L (r + 1),
    (∀ p : FinitePlace K, H.base (.inr p) = finiteIntegralHaar K (r + 1) p ∧
      H.upper (.inr p) = finiteWeilProductHaar K L (r + 1) p) ∧
    (∀ a : InfinitePlace K, H.base (.inl a) = mF a ∧ H.upper (.inl a) = A.mWeil a) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ (t : Finset (FinitePlace K)), s ⊆ t →
      ∀ P : CyclicMatchedFiniteTests K L r σ l H t,
        let f : AdelicGroupPoints K G → ℂ := fun x =>
          test K (r + 1) t (archimedeanTensorTest K (r + 1) (fun a => (A.lower a).value))
            P.lower (GeneralLinearGroupPoints.adelicHomeomorph K (r + 1) x)
        let φ : AdelicGroupPoints K W → ℂ := fun x =>
          test L (r + 1) (numberFieldExceptionalPreimage (L := L) t)
            (archimedeanTensorTest L (r + 1) (fun w => (A.upper w).value))
            P.upper (cyclicWeilAdelicHomeomorph K L r x)
        ∃ (hφ : Integrable φ Measure.haar) (hf : Integrable f Measure.haar),
          let R := fullAEL2CuspidalIntegratedAction K G parabolicDynamic hGF Z zF hiF PUnit zIso hcF
            Measure.haar f hf
          let B := (SE).orthogonalProjectionOnto ∘L (RW φ hφ ∘L J) ∘L (SE).subtypeL
          let RF := fun Q : D.ordinary => Q.val.orthogonalProjectionOnto ∘L R ∘L Q.val.subtypeL
          let RE := fun Q : D.twisted => Q.val.orthogonalProjectionOnto ∘L B ∘L Q.val.subtypeL
          (∀ Q : D.ordinary, IsTraceClass (E := Q.val) (RF Q)) ∧
          (∀ Q : D.twisted, IsTraceClass (E := Q.val) (RE Q)) ∧
          HasSum (fun Q : D.ordinary => operatorTrace (E := Q.val) (RF Q)) (operatorTrace (RG f hf)) ∧
          HasSum (fun Q : {Q : D.twisted // D.perm Q = Q} => operatorTrace (E := Q.1.val) (RE Q.1))
            (operatorTrace (RW φ hφ ∘L J)) ∧
          operatorTrace (RW φ hφ ∘L J) = (c : ℂ) * operatorTrace (RG f hf)

set_option allowUnsafeReducibility true in
attribute [local irreducible] AffineWeil.groupScheme in
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
theorem cyclicScalarCuspidalSpectralComparison :
    CyclicScalarCuspidalSpectralComparisonStatement K L r σ s₀ l A D := by
  intro hGM hTF hσ hmF hmL
  let hAffine : IsAffine (W).X.left := scalarSpectralWeilAffine K L r
  let hFiniteType : LocallyOfFiniteType (W).X.hom := scalarSpectralWeilFiniteType K L r
  let hIndex : (characterRestrict zE).range.FiniteIndex := scalarSpectralWeilCharacterIndex K L r
  let hUnimodular : (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
    scalarSpectralWeilUnimodular K L r
  let _ : ∀ Q : D.ordinary, CompleteSpace Q.val := D.ordinary_complete
  let _ : ∀ Q : D.twisted, CompleteSpace Q.val := D.twisted_complete
  have hComparison := cyclicScalarMatchedConvolutionTrace K L r s₀ σ l A hGM hTF hσ hmF hmL
  dsimp only at hComparison
  obtain ⟨s, hs, H, hFin, hInf, hΘ, hΘμ, c, hc, hcomp⟩ := hComparison
  refine ⟨s, hs, H, hFin, hInf, c, hc, ?_⟩
  intro t ht P f φ
  have hTest := hcomp t ht P
  obtain ⟨hφ, hf, htcE, htcF, hrE, hrF, heq⟩ := hTest
  have hOrd := (groupSchemeTwistedCuspidalSpectralExpansion K G parabolicDynamic hGF Z zF hiF
    PUnit zIso hcF Measure.haar f hf htcF hrF).1.2.2 D.ordinary D.ordinary_sum
  have hUpper := @groupSchemeTwistedCuspidalSpectralExpansion.{u} K _ _ W hAffine hFiniteType
    parabolicDynamic hGE Z zE hiE hIndex PUnit inferInstance zIso hcE hUnimodular
    Measure.haar φ hφ htcE hrE
  have hTw := hUpper.2 Θ D.hΘ D.hΘμ
  have hTwisted := hTw.2.2 D.twisted
    (fun P hP => (D.twisted_irreducible P hP).2.2.1) D.twisted_sum D.perm D.perm_spec
  dsimp only at hOrd hTwisted ⊢
  exact ⟨hφ, hf, hOrd.1, hTwisted.1, hOrd.2.2, hTwisted.2.2, heq⟩

end Langlands.TraceFormula
