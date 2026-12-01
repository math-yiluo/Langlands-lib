import Langlands.TraceFormula.DivisionAlgebraProductTraceComparisonStatement
import Langlands.TraceFormula.GlobalizationFiniteTest
import Langlands.TraceFormula.GeneralLinearTensorCuspidalHilbertSchmidtPositiveRank
import Langlands.TraceFormula.GeneralLinearRadicalIntegralVanishingProof
import Langlands.TraceFormula.GroupSchemeCuspidalImageProof
import Langlands.Automorphic.GroupSchemeRestrictionCanonicalCuspidalL2

/-! # Matrix product tests and their cuspidal image -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2200
set_option maxHeartbeats 2800000

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.HarmonicAnalysis (SchwartzBruhat)
open Langlands.BaseChange (HasVanishingConstantTerms IsEllipticSupported)
open Langlands.JacquetLanglands (IsRegularElliptic)
open GlobalizationTensor

section Canonical

variable (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (hPD : ParabolicDynamicStatement.{0}) (hG : IsConnectedReductive G)

/-- The canonical integrated action of a test with vanishing translated radical integrals
has image in the canonical cuspidal submodule. -/
theorem canonicalIntegratedAction_mem_cuspidal
    (f : C_c(AdelicGroupPoints F G, ℂ))
    (hf : Integrable f (Measure.haar : Measure (AdelicGroupPoints F G)))
    (hvanish : ∀ (P : ProperRationalParabolic G) (x y : AdelicGroupPoints F G),
      ∫ n, f (x * (n : AdelicGroupPoints F G) * y) ∂properParabolicHaarMeasure F G hPD hG P = 0)
    (x : Lp ℂ 2 (canonicalMeasure F G)) :
    canonicalIntegratedAction F G hG f hf x ∈
      canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter hPD hG := by
  let T := canonicalTorus F G
  let i := canonicalComponent F G
  let : (characterRestrict i).range.FiniteIndex := canonical_finiteIndex F G hG
  let := AdelicGroupPoints.normOneHaarRightInvariant F G hG.smooth hG.connectedSpace
  have hs := isSplitComponent_canonicalComponent F G
  obtain ⟨I, hI, ⟨e⟩⟩ := hs.1.1.1
  let : Fintype I := Fintype.ofFinite I
  let hi := canonical_characterRestrict_injective F G centralSplitTorusCharacter hG
  let hc := hs.1.2
  let Φ := canonicalL2Equiv F G
  let mG : Measure (AdelicGroupPoints F G) := Measure.haar
  let u := Φ.symm x
  let R := haarQuotientL2IntegratedAction F G T i hi I e hc mG f hf
  let hInv := haarQuotientMeasureRightInvariant F G T i hi I e hc
  have hu := groupSchemeCuspidalImage F G hPD hG T i hi I e hc f hf hvanish u
  have hΦ : Φ (R u) = canonicalIntegratedAction F G hG f hf x := by
    have hint := haarQuotientL2ActionIntegrand_integrable F G T i hi I e hc
      mG f hf u
    change Φ (R u) = ∫ g, f g • canonicalL2RightAction F G centralSplitTorusCharacter hG g x ∂mG
    rw [show R u = _ from haarQuotientL2IntegratedAction_apply F G T i hi I e hc
      mG f hf u]
    change Φ.toLinearIsometry.toContinuousLinearMap (∫ g,
      f g • quotientL2RightAction F G T i _ hInv g u ∂mG) = _
    rw [← Φ.toLinearIsometry.toContinuousLinearMap.integral_comp_comm hint]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun g => by
      change Φ (f g • quotientL2RightAction F G T i _ hInv g u) =
        f g • canonicalL2RightAction F G centralSplitTorusCharacter hG g x
      rw [map_smul, canonicalL2Equiv_rightAction,
        show Φ u = x from Φ.apply_symm_apply x]
  rw [← hΦ, mem_canonicalFullAEL2CuspidalSubmodule_iff]
  change Φ.symm (Φ (R u)) ∈ fullAEL2CuspidalSubmodule F G hPD hG T i hi I e hc
  rwa [Φ.symm_apply_apply]

end Canonical

section Matrix

variable (F : Type) [Field F] [NumberField F] (n : ℕ)

set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
set_option hygiene false in
local notation "P" => Langlands.Global.FinitePlace F

local instance productTestMatrixAffine : IsAffine (GLₙ).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)
local instance productTestMatrixSmooth : Smooth (GLₙ).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

variable (S : Finset P) (a : ArchimedeanGL.SmoothCompactKernel F n)
  (b : ∀ p : P, SchwartzBruhat (GeneralLinear n (FiniteCompletion F p)))

local notation "f₀" => adelicTestTensor F n a (finiteTest F n S b)
local notation "e" => GeneralLinearGroupPoints.adelicHomeomorph F n

/-- The matrix product of the archimedean kernel, the local tests and the integral
characteristic functions is the tensor made from `finiteTest`. -/
theorem eq_adelicTestTensor_of_factorization (f : AdelicGroupPoints F GLₙ → ℂ)
    (hf : IsAdelicInfiniteFactorization F GLₙ S
      (fun x => a.1.1 (GeneralLinearGroupPoints.infiniteEquiv F n x))
      (fun p x => b p (localGLEquiv F n (.inr p) x)) (glIntegralSubgroup F n) f) :
    f = fun g => f₀ (e g) := by
  classical
  funext g
  have hInf := GeneralLinearGroupPoints.infiniteHomeomorph_infinite F n g
  have hLoc (p : P) : finiteComponent F n p (e g) = localGLEquiv F n (.inr p) (atPlace F GLₙ (.inr p) g) :=
    finiteComponent_adelicHomeomorph F n p g
  let O := {x : AdelicGroupPoints F GLₙ | ∀ p ∉ S, atPlace F GLₙ (.inr p) x ∈ glIntegralSubgroup F n p}
  have hAway : awayComponent F n S (e g) ∈ FiniteAdelicGL.awayIntegral F n (· ∈ S) ↔ g ∈ O := by
    rw [FiniteAdelicGL.mem_awayIntegral]
    constructor
    · intro h p hp
      have hp' := h ⟨p, hp⟩
      rw [awayComponent_apply, hLoc] at hp'
      exact hp'
    · intro h p
      rw [awayComponent_apply, hLoc]
      exact h p p.2
  have hprod : (∏ v : S, b v (finiteComponent F n v (e g))) =
      ∏ p ∈ S, b p (localGLEquiv F n (.inr p) (atPlace F GLₙ (.inr p) g)) :=
    (Finset.prod_coe_sort S (fun p => b p (finiteComponent F n p (e g)))).trans
      (Finset.prod_congr rfl fun p _ => congrArg (b p) (hLoc p))
  have hArch :
      ArchimedeanGL.kernelToContinuousMap F n a (AdelicGL.infinite F n (e g)) =
      a.1.1 (GeneralLinearGroupPoints.infiniteEquiv F n (AdelicGroupPoints.infinite F GLₙ g)) :=
    congrArg a.1.1 hInf.symm
  rw [hf g, adelicTestTensor_finiteTest, hprod, hArch]
  change O.indicator _ g =
    a.1.1 (GeneralLinearGroupPoints.infiniteEquiv F n (AdelicGroupPoints.infinite F GLₙ g)) *
      (_ * awayCharacteristic F n S (awayComponent F n S (e g)))
  by_cases hg : g ∈ O
  · rw [Set.indicator_of_mem hg, awayCharacteristic_of_mem _ _ _ (hAway.mpr hg), mul_one]
  · rw [Set.indicator_of_notMem hg]
    have hzero : awayCharacteristic F n S (awayComponent F n S (e g)) = 0 :=
      Set.indicator_of_notMem (fun h => hg (hAway.mp h)) _
    rw [hzero, mul_zero, mul_zero]

/-- A regular elliptic local factor puts the closed support of the tensor in
the regular elliptic set at that place. -/
theorem isRegularElliptic_of_mem_tsupport_productTest (v : P) (hv : v ∈ S)
    (h : IsEllipticSupported (b v : GeneralLinear n (FiniteCompletion F v) → ℂ))
    (g : AdelicGL F n) (hg : g ∈ tsupport f₀) :
    IsRegularElliptic (FiniteAdelicGL.localProjection F n v (AdelicGL.finite F n g)) := by
  apply h
  have hmem := finiteComponent_mem_tsupport F n S b a v hv g hg
  rwa [Hecke.TestFunction.tsupport_eq_support] at hmem

/-- The canonical integrated action of the tensor lands in the cuspidal submodule
if a finite factor has vanishing constant terms. -/
theorem canonicalIntegratedAction_mem_cuspidal_productTest
    (hPD : ParabolicDynamicStatement.{0}) (hG : IsConnectedReductive GLₙ)
    (v : P) (hv : v ∈ S)
    (h : HasVanishingConstantTerms (b v : GeneralLinear n (FiniteCompletion F v) → ℂ))
    (hf : Integrable (fun g => f₀ (e g)) (Measure.haar : Measure (AdelicGroupPoints F GLₙ)))
    (x : Lp ℂ 2 (canonicalMeasure F GLₙ)) :
    canonicalIntegratedAction F GLₙ hG (fun g => f₀ (e g)) hf x ∈
      canonicalFullAEL2CuspidalSubmodule F GLₙ centralSplitTorusCharacter hPD hG := by
  let tensor := CompactSmoothAdelicGLTest.tensor F n a (finiteTest F n S b)
  have hcont : Continuous f₀ := CompactSmoothAdelicGLTest.continuous F n tensor
  have hcpt : HasCompactSupport f₀ := CompactSmoothAdelicGLTest.hasCompactSupport F n tensor
  let f : C_c(AdelicGroupPoints F GLₙ, ℂ) :=
    ⟨⟨fun g => f₀ (e g), hcont.comp (e).continuous⟩, hcpt.comp_homeomorph (e).toHomeomorph⟩
  have hv' := generalLinearRadicalIntegralVanishing F n hPD hG v f₀ hcont
    hcpt (adelicTestTensor_finiteTest_twoBlock_vanishing F n S b a v hv h)
  exact canonicalIntegratedAction_mem_cuspidal F GLₙ hPD hG f hf hv' x

end Matrix

end Langlands.TraceFormula
