import Langlands.Automorphic.GeneralLinearCuspidalMultiplicityOneProof
import Langlands.Automorphic.GeneralLinearFullAEL2CuspidalCompactnessProof
import Langlands.Automorphic.GroupSchemeFullAEL2CuspidalDecompositionProof
import Langlands.TraceFormula.GroupSchemeCuspidalCharacterMultiplier
import Langlands.TraceFormula.GroupSchemeTwistedCuspidalSpectralExpansionProof
import Langlands.TraceFormula.HilbertSumCharacterTwistPermutation

/-! # The character-weighted cuspidal spectral expansion for general linear groups -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula

local instance characterCuspidalAffine (F : Type u) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance characterCuspidalSmooth (F : Type u) [Field F] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

variable (F : Type u) [Field F] [NumberField F] (n : ℕ) (hPD : ParabolicDynamicStatement.{u})

set_option hygiene false in
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)

variable (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I) (hc : IsCentral i)
  [(Measure.haar : Measure (normOneSubgroup F G)).IsMulRightInvariant]

set_option hygiene false in
local notation "A" => AdelicGroupPoints F G
set_option hygiene false in
local notation "Γ" => positiveRationalSubgroup F G T i
set_option hygiene false in
local notation "hG" => isConnectedReductive_generalLinear F (Fin n)
local notation "μQ" => positiveRationalQuotientHaarMeasure F G T i
local notation "S" => fullAEL2CuspidalSubmodule F G hPD hG T i hi I e hc
local notation "π" => fullAEL2CuspidalBoundedRightAction F G hPD hG T i hi I e hc

variable (ω : A →* Circle) (hΓ : ∀ g ∈ Γ, ω g = 1) (hω : Continuous ω)
  (hU : ∀ (P : ProperRationalParabolic G)
    (x : AdelicSubgroupPoints.adelicPoints F G (properRationalParabolicRadicals hPD hG P)),
      ω (x : A) = 1)

local notation "M" => positiveQuotientCharacterMultiplier F G T i hi I e hc ω hΓ hω
local notation "M₀" => groupSchemeCuspidalCharacterMultiplier F G hPD hG T i hi I e hc ω hΓ hω hU

/-- A cuspidal Hilbert sum and its permutation under multiplication by the weight. -/
structure GeneralLinearCharacterCuspidalSpectra where
  summands : Set (Submodule ℂ S)
  irreducible : ∀ P ∈ summands, IsIrreducibleClosedSummand π P
  complete : ∀ P : summands, CompleteSpace P.val
  sum : letI := complete
    IsHilbertSum ℂ (fun P : summands => P.val) (fun P : summands => P.val.subtypeₗᵢ)
  perm : summands ≃ summands
  perm_spec : ∀ P : summands,
    P.val.map (M₀).toLinearEquiv.toLinearMap = (perm P).val

set_option maxHeartbeats 1300000 in
/-- Cuspidal compactness and multiplicity one give a permuted Hilbert sum
independently of the test used in the trace. -/
theorem nonempty_generalLinearCharacterCuspidalSpectra :
    Nonempty (GeneralLinearCharacterCuspidalSpectra F n hPD T i hi I e hc ω hΓ hω hU) := by
  obtain ⟨J, hJ, hSum, -⟩ := groupSchemeFullAEL2CuspidalDecomposition F G hPD hG T i hi I e hc
    (generalLinearFullAEL2CuspidalCompactness F n hPD hG T i hi I e hc)
  let hComplete : ∀ P : J, CompleteSpace P.val :=
    fun P => (hJ P.val P.property).2.1.completeSpace_coe
  let : ∀ P : J, CompleteSpace P.val := hComplete
  have hOne := generalLinearCuspidalMultiplicityOne F n hPD T i hi I e hc
  obtain ⟨perm, hPerm⟩ := hilbertSumCharacterTwistPermutation S A π
    (norm_fullAEL2CuspidalBoundedRightAction F G hPD hG T i hi I e hc)
    J hJ hSum hOne ω⁻¹ M₀
    (groupSchemeCuspidalCharacterMultiplier_intertwines F G hPD hG T i hi I e hc ω hΓ hω hU)
  exact ⟨⟨J, hJ, hComplete, hSum, perm, hPerm⟩⟩

variable (D : GeneralLinearCharacterCuspidalSpectra F n hPD T i hi I e hc ω hΓ hω hU)
  (ν : Measure A) (f : A → ℂ) (hf : Integrable f ν)

local notation "R" => haarQuotientL2IntegratedAction F G T i hi I e hc ν f hf
local notation "R₀" => fullAEL2CuspidalIntegratedAction F G hPD hG T i hi I e hc ν f hf

/-- For a trace-class test action with cuspidal image, the trace weighted by
character multiplication is the absolutely convergent sum of its fixed-summand traces. -/
def GeneralLinearCharacterCuspidalTraceExpansionStatement : Prop :=
  IsTraceClass R → (∀ φ, R φ ∈ S) →
    letI := D.complete
    let B : S →L[ℂ] S := R₀ ∘L (M₀).toContinuousLinearEquiv.toContinuousLinearMap
    let Bp (P : D.summands) := P.val.orthogonalProjectionOnto ∘L B ∘L P.val.subtypeL
    let t (P : D.summands) := operatorTrace (E := P.val) (Bp P)
    IsTraceClass B ∧ operatorTrace B = operatorTrace (R ∘L (M).toContinuousLinearEquiv.toContinuousLinearMap) ∧
      (∀ P, IsTraceClass (E := P.val) (Bp P)) ∧ Summable (fun P => ‖t P‖) ∧
      HasSum (fun P : {P : D.summands // D.perm P = P} => t P.val)
        (operatorTrace (R ∘L (M).toContinuousLinearEquiv.toContinuousLinearMap))

set_option maxHeartbeats 1500000 in
theorem generalLinearCharacterCuspidalTraceExpansion :
    GeneralLinearCharacterCuspidalTraceExpansionStatement F n hPD T i hi I e hc ω hΓ hω hU D ν f hf := by
  intro hTC hRange
  let : ∀ P : D.summands, CompleteSpace P.val := D.complete
  let J := (M).toContinuousLinearEquiv.toContinuousLinearMap
  let B := R₀ ∘L (M₀).toContinuousLinearEquiv.toContinuousLinearMap
  have hVal := fullAEL2CuspidalIntegratedAction_val F G hPD hG T i hi I e hc ν f hf
  have hB : B = (S).orthogonalProjectionOnto ∘L (R ∘L J) ∘L (S).subtypeL := by
    apply eq_compression_of_val
    intro φ
    exact hVal (M₀ φ)
  have hInv (P : Submodule ℂ S) [CompleteSpace P]
      (hP : ∀ a, ∀ x ∈ P, π a x ∈ P) (y : S) (hy : y ∈ P) : R₀ y ∈ P := by
    change (∫ a, f a • fullAEL2CuspidalRightAction F G hPD hG T i hi I e hc a y ∂ν) ∈ P
    exact integral_mem_of_forall_mem P
      (fullAEL2CuspidalActionIntegrand_integrable F G hPD hG T i hi I e hc ν f hf y)
      (fun a => P.smul_mem (f a) (hP a y hy))
  have hExpand := twisted_compression_hilbertSum_trace S π R J R₀ hVal hInv hTC hRange
  dsimp only at hExpand
  rw [← hB] at hExpand
  refine ⟨hExpand.1, hExpand.2.1, hExpand.2.2 D.summands
    (fun P hP => (D.irreducible P hP).2.2.1) D.sum D.perm ?_⟩
  intro P φ hφ
  refine ⟨M₀ φ, ?_, rfl⟩
  rw [← D.perm_spec P]
  exact ⟨φ, hφ, rfl⟩

end Langlands.TraceFormula
