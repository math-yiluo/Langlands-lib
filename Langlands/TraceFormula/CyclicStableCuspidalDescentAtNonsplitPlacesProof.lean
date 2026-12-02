import Langlands.TraceFormula.CyclicStableCuspidalDescentAtNonsplitPlacesStatement
import Langlands.TraceFormula.CyclicBaseChangeSplitCentreComparisonProducer
import Langlands.TraceFormula.CyclicStableCuspidalSpectralComparisonSplitCentre
import Langlands.TraceFormula.GeneralLinearBaseChangeGlobalMatchingProof
import Langlands.TraceFormula.SigmaEllipticTwistedTraceCentralCharacterReduction
import Langlands.Automorphic.Unramified.CuspidalSpectralRigidityProof
import Langlands.Automorphic.Unramified.CyclicCuspidalFiberProof
import Langlands.BaseChange.FundamentalLemma
import Langlands.BaseChange.TwistedSupercuspidalEllipticNonvanishing
import Langlands.BaseChange.TwistedTraceRegularNonvanishing

/-! # Descent of a stable cusp at two non-split places from local matching -/

noncomputable section

universe u uV uW

set_option autoImplicit false

open MeasureTheory
open Langlands.Automorphic Langlands.Automorphic.Unramified Langlands.BaseChange
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.HarmonicAnalysis
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
open scoped TensorProduct

namespace Langlands.TraceFormula

attribute [local instance] stableDescentNonsplitRationalAddCommGroup
  stableDescentNonsplitContinuousAddCommGroup stableDescentNonsplitSmoothAddCommGroup
  stableDescentNonsplitFormsAddCommGroup stableDescentNonsplitLocalSpaceAddCommGroup

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
set_option synthInstance.maxHeartbeats 500000 in
/-- The simple trace comparison gives a unitary cuspidal weak descent when the local matching
of cusp forms is available. -/
theorem cyclicStableCuspidalDescentAtNonsplitPlacesReduction :
    CyclicStableCuspidalDescentAtNonsplitPlacesReductionStatement.{u, uV, uW} := by
  classical
  intro hCusp F E _ _ _ _ _ _ _ _ σ l hl hσ v w hw v' w' hv' hw' r T P hUnitary hStable hsc hsc'
  obtain ⟨t, -, hSplit, hStableTwist⟩ :=
    cuspidalGaloisStableSplitCentreTwist.{u, u} F E σ r T hUnitary hStable
  let χ := HeckeCharacter.normPower F ((t : ℂ) * Complex.I)
  let ν := χ.normComp (L := E)
  have hν : ν = HeckeCharacter.normPower E ((t : ℂ) * Complex.I) := normComp_normPower _
  let U := T.heckeDeterminantTwist ν
  let Q := P.heckeDeterminantTwist ν
  have hSplitU : CuspidalPairPoles.IsTrivialOnSplitCentre U := by
    change CuspidalPairPoles.IsTrivialOnSplitCentre (T.heckeDeterminantTwist ν)
    rwa [hν]
  have hStableU : U.isoClass.IsGaloisStable σ := by
    change (T.heckeDeterminantTwist ν).isoClass.IsGaloisStable σ
    rwa [hν]
  have hSuper := heckeDeterminantTwistSupercuspidal E T P ν w.1 hsc
  have hSuper' := heckeDeterminantTwistSupercuspidal E T P ν w'.1 hsc'
  have hDescent : ∃ S : CuspidalOperatorRealization F r,
      HasUnitaryCentralCharacter S ∧
        CuspidalOperatorRealization.IsoClass.IsWeakBaseChangeOf.{u, u, uV, uW}
          U.isoClass S.isoClass := by
    let : Module.Finite F E := hσ.1
    have hGalois := hσ.isGalois_and_zpowers
    have : IsGalois F E := hGalois.1
    have : IsCyclic (E ≃ₐ[F] E) := ⟨⟨σ, hGalois.2⟩⟩
    have hLocalSuper := ((Q.localComponent w.1).isSupercuspidal_iff_representation).mp hSuper
    have hChoice := cyclicScalarPlaceTestChoice_elliptic F E r σ hCusp
      twistedTraceRegularNonvanishing l hσ v ⟨w, hw⟩ v' hv' w' hw' U Q hSuper'
    have hComparison := cyclicScalarSphericalTraceComparisonDischarge.{u, uV, uW, u}
      F E r σ l v w hw U Q _ _ generalLinearBaseChangeGlobalMatching fundamentalLemma
      (cuspidalSpectralRigidity.{u, u}.2.2 E) hσ hl.two_le ‹IsUnramifiedAtInfinitePlaces F E›
      hStableU hSplitU hLocalSuper.1 hLocalSuper.2.1 hChoice
    have hSpherical := cyclicBaseChangeSphericalComparisonAt_of_uniquePlace hσ v w hw Q hComparison
    let K := v.adicCompletion F
    let L := K ⊗[F] E
    let : ValuativeRel K := (CompletionPadic.topologicalData v).valuativeRel
    have : IsNonarchimedeanLocalField K := (CompletionPadic.topologicalData v).localField
    let : TopologicalSpace L := moduleTopology K L
    have : IsModuleTopology K L := ⟨rfl⟩
    have : IsTopologicalRing L := IsModuleTopology.isTopologicalRing K _
    have := LocalFieldTopology.generalLinear_t2Space K (r + 1)
    have := LocalFieldTopology.generalLinear_locallyCompactSpace K (r + 1)
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace K (r + 1)
    have := generalLinear_t2Space_of_finite K L (r + 1)
    have := generalLinear_locallyCompactSpace_of_finite K L (r + 1)
    have := generalLinear_totallyDisconnectedSpace_of_finite K L (r + 1)
    let : MeasurableSpace (GeneralLinear (r + 1) K) := borel _
    have : BorelSpace (GeneralLinear (r + 1) K) := ⟨rfl⟩
    let : MeasurableSpace (GeneralLinear (r + 1) L) := borel _
    have : BorelSpace (GeneralLinear (r + 1) L) := ⟨rfl⟩
    obtain ⟨hτ, B, μF, hμF, μE, hμE, hTrace⟩ := hSpherical
    let : μF.IsHaarMeasure := hμF
    let : μE.IsHaarMeasure := hμE
    obtain ⟨k, S, _, hS, _, _, hSum⟩ :=
      cuspidalHeckeTraceAssembly.{u, u, uV, uW, u, u, u, u} cyclicCuspidalFiber
        F E r U Q v μF _ _ _ hTrace.to_heckeComparison
    obtain ⟨φ, hφ, hNonzero⟩ := exists_sigmaEllipticSupported_twistedDistribution_ne_zero_uniquePlace
      w hw twistedSupercuspidalEllipticNonvanishing hσ (Nat.succ_pos r)
      (Q.localComponent w.1).representation hLocalSuper.2 hLocalSuper.1 hτ B μE
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
    have hLocalCyclic : IsCyclicAlgebra
        (Algebra.TensorProduct.congr AlgEquiv.refl σ : L ≃ₐ[K] L) l :=
      isCyclicAlgebra_localGalois F E σ l (.inr v) hσ
    obtain ⟨f, hf⟩ := exists_isEllipticNormTestPair hLocalCyclic μF μE φ hφ
    have hNonempty : Nonempty (Fin k) := by
      by_contra hEmpty
      let : IsEmpty (Fin k) := not_nonempty_iff.mp hEmpty
      exact hNonzero ((hSum ⟨(φ, f), hf⟩).trans (Finset.sum_of_isEmpty _))
    obtain ⟨i⟩ := hNonempty
    exact ⟨S i, (hS i).1, (hS i).2.1⟩
  obtain ⟨S, hS, hBase⟩ := hDescent
  have hχinv : ∀ a, ‖(χ⁻¹ a : ℂ)‖ = 1 := by
    intro a
    change ‖(((χ a)⁻¹ : ℂˣ) : ℂ)‖ = 1
    rw [Units.val_inv_eq_inv_val, norm_inv, NormPowerTwist.norm_normPower_ofReal_mul_I t, inv_one]
  have hUntwisted := CuspidalOperatorRealization.heckeDeterminantTwist_isWeakBaseChangeOf
    (T := U) (S := S) χ⁻¹ hBase
  change CuspidalOperatorRealization.IsoClass.IsWeakBaseChangeOf.{u, u, uV, uW}
    ((T.heckeDeterminantTwist (χ.normComp (L := E))).heckeDeterminantTwist
      ((χ⁻¹).normComp (L := E))).isoClass (S.heckeDeterminantTwist χ⁻¹).isoClass at hUntwisted
  rw [normComp_inv, heckeDeterminantTwist_heckeDeterminantTwist_inv_cuspidal] at hUntwisted
  exact ⟨S.heckeDeterminantTwist χ⁻¹,
    hasUnitaryCentralCharacter_heckeDeterminantTwist r hS χ⁻¹ hχinv, hUntwisted⟩

end Langlands.TraceFormula
