import Langlands.TraceFormula.TwistedDiscrete.AdelicTraceCount
import Langlands.TraceFormula.TwistedDiscrete.HeightConcentration
import Langlands.Automorphic.GroupSchemeCanonicalCuspidalTraceClassProof
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof

/-! # Polynomial counting on the canonical cuspidal subspace -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {X : Fin n → smoothModel F d}
  (hG : IsConnectedReductive G)
local notation "H" => AdelicGroupPoints F G
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "μ" => canonicalMeasure F G
local notation "dg" => (Measure.haar : Measure H)
local notation "E" => Lp ℂ 2 μ
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter hG
local notation "S" => canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter
  parabolicDynamic hG

/-- Every smooth compactly supported test on the full adelic group acts by a
trace-class operator on the canonical almost-everywhere cuspidal subspace. -/
theorem hasTraceClassTests_cuspidal : HasTraceClassTests hG S := by
  classical
  let hPD := parabolicDynamic.{0}
  let T := canonicalTorus F G
  let i := canonicalComponent F G
  have hs : IsSplitComponent i := isSplitComponent_canonicalComponent F G
  obtain ⟨I, _, ⟨e⟩⟩ := hs.1.1.1
  let : Fintype I := Fintype.ofFinite I
  let := canonical_finiteIndex F G hG
  let := normOneHaar_isMulRightInvariant_of_connectedReductive F G hG
  let hq := canonicalSubgroup_eq_imageSubgroup F G
  let hi := canonical_characterRestrict_injective F G centralSplitTorusCharacter hG
  let hc := hs.1.2
  let hInv := canonicalMeasure_rightInvariant F G centralSplitTorusCharacter hG
  let P := fullAEL2CuspidalSubmodule F G hPD hG T i hi I e hc
  have hS := isClosed_canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter hPD hG
  let : CompleteSpace S := hS.completeSpace_coe
  let : CompleteSpace P :=
    (fullAEL2CuspidalClosedSubmodule F G hPD hG T i hi I e hc).isClosed.completeSpace_coe
  let U : P ≃ₗᵢ[ℂ] S := fullAEL2CuspidalEquiv F G hPD hG hq hi I e hc
  let πP := fullAEL2CuspidalBoundedRightAction F G hPD hG T i hi I e hc
  let πS := canonicalFullAEL2CuspidalBoundedRightAction F G hPD hG
  let J : P →ₗᵢ[ℂ] E := (S).subtypeₗᵢ.comp U.toLinearIsometry
  have hj (g : H) (x : S) : J (πP g (U.symm x)) = π₀ g (x : E) := by
    have h : U (πP g (U.symm x)) = πS g (U (U.symm x)) :=
      fullAEL2CuspidalEquiv_rightAction F G hPD hG hq hi I e hc hInv g (U.symm x)
    rw [U.apply_symm_apply] at h
    exact congrArg Subtype.val h
  refine ⟨hS, ?_⟩
  intro f hf
  let k : C_c(H, ℂ) := ⟨⟨f, hf.1.1⟩, hf.2.1⟩
  have hki : Integrable k dg := k.continuous.integrable_of_hasCompactSupport k.hasCompactSupport
  let A := fullAEL2CuspidalIntegratedAction F G hPD hG T i hi I e hc dg k hki
  have hA : IsTraceClass A :=
    (groupSchemeFullAEL2CuspidalSpectral F G hPD hG T i hi I e hc).2.1 k hki hf
  let U₁ := U.toLinearIsometry.toContinuousLinearMap
  let U₂ := U.symm.toLinearIsometry.toContinuousLinearMap
  refine ⟨(U₁.comp A).comp U₂, isTraceClass_sandwich A U₁ U₂ hA, fun x => ?_⟩
  change J (∫ g, f g • πP g (U.symm x) ∂dg) = _
  refine (J.integral_comp_comm _).symm.trans (integral_congr_ae ?_)
  refine Filter.Eventually.of_forall fun g => ?_
  change J (f g • πP g (U.symm x)) = f g • π₀ g (x : E)
  rw [map_smul, hj]

/-- Convolution by a full adelic test, acting inside the canonical cuspidal space. -/
def cuspidalConvolution (f : H → ℂ) (hf : IsAdelicTestFunction F G f) : S →L[ℂ] S :=
  ((hasTraceClassTests_cuspidal hG).choose_spec f hf).choose

theorem cuspidalConvolution_apply (f : H → ℂ) (hf : IsAdelicTestFunction F G f) (x : S) :
    (cuspidalConvolution hG f hf x : E) = ∫ g, f g • π₀ g (x : E) ∂dg :=
  ((hasTraceClassTests_cuspidal hG).choose_spec f hf).choose_spec.2 x

theorem isTraceClass_cuspidalConvolution (f : H → ℂ) (hf : IsAdelicTestFunction F G f) :
    letI : CompleteSpace S :=
      (isClosed_canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter
        parabolicDynamic hG).completeSpace_coe
    IsTraceClass (cuspidalConvolution hG f hf) :=
  ((hasTraceClassTests_cuspidal hG).choose_spec f hf).choose_spec.1

variable {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}

/-- One bound works on the cuspidal subspace for ordinary discrete eigenrows and
for all normalized central twists, without compactness of the quotient. -/
theorem exists_cuspidalEigenrowBound (hU : IsCompact (U : Set Hf))
    (hs : SmoothOfRelativeDimension d G.X.hom)
    (hX : let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v;
      Submodule.span ℝ (Set.range X) = ⊤) :
    ∃ (C : ℝ) (b : ℕ), 0 ≤ C ∧
      EigenrowBoundOn hs (normOneTangent hs hG ∘ X) π₀ U S C b ∧
      ∀ (A : Type*) [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
        (B : Datum hG A), EigenrowBoundOn hs (normOneTangent hs hG ∘ X) B.action U S C b := by
  have ha : AgreesOnNormOne hG π₀ := fun _ _ _ => rfl
  obtain ⟨C, b, hC, hc⟩ := ha.exists_eigenrowBoundOn (norm_canonicalL2RightAction hG)
    hU hs hX (hasTraceClassTests_cuspidal hG)
  refine ⟨C, b, hC, hc, ?_⟩
  intro A _ _ _ B R hR I _ e he heS hel
  apply hc R hR I e he heS
  intro i
  obtain ⟨s, hsR, hy⟩ := hel i
  exact ⟨s, hsR, B.discreteEigenblock_le hU (fun j => normOneTangent_direction hs hG (X j)) s hy⟩

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
