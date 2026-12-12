import Langlands.TraceFormula.BaseSpectralCharacterTwistedTrace
import Langlands.TraceFormula.CyclicScalarSphericalInsertion
import Langlands.TraceFormula.CyclicScalarSummandSphericalCharacters
import Langlands.TraceFormula.GeneralLinearDeterminantCuspidalSpectralExpansion
import Langlands.TraceFormula.RestrictedSphericalInsertion

/-! # Spherical insertions in determinant-weighted cuspidal traces -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.BaseChange
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme Langlands.HarmonicAnalysis
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Hecke Langlands.Unramified
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000

variable (F : Type u) [Field F] [NumberField F] (r : ℕ)

set_option hygiene false in
local notation "n" => (r + 1)
set_option hygiene false in
local notation "G" => cyclicBaseGroup F n
set_option hygiene false in
local notation "Places" => Langlands.Global.FinitePlace F
set_option hygiene false in
local notation "Gp" p => PlaceGroupPoints F G (.inr p)
set_option hygiene false in
local notation "U" => baseSpectralIntegralSubgroup F n
set_option hygiene false in
local notation "μ" => baseSpectralFiniteHaar F n
set_option hygiene false in
local notation "hUc" => isCompact_glIntegralSubgroup F n

private local instance : IsAffine (G).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)
private local instance : Smooth (G).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)
private local instance (p : Places) : MeasurableSpace (Gp p) := borel _
private local instance (p : Places) : BorelSpace (Gp p) := ⟨rfl⟩
private local instance (p : Places) : LocallyCompactSpace (Gp p) := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  exact (localMatrixHomeomorph F n p).toHomeomorph.locallyCompactSpace_iff.mpr
    (LocalFieldTopology.generalLinear_locallyCompactSpace (FiniteCompletion F p) n)
private local instance (p : Places) : TotallyDisconnectedSpace (Gp p) := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (FiniteCompletion F p) n
  exact (localMatrixHomeomorph F n p).symm.totallyDisconnectedSpace
private local instance (p : Places) : (μ p).IsHaarMeasure := baseSpectralFiniteHaar_isHaar F n p

variable (detChar : HeckeCharacter F) (hdetChar : detChar.HasFiniteOrder) (hPD : ParabolicDynamicStatement.{u})
  (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I) (hc : IsCentral i)
  [(Measure.haar : Measure (normOneSubgroup F G)).IsMulRightInvariant]
  (mInf : Measure (InfiniteAdelicGroupPoints F G)) (ν : Measure (AdelicGroupPoints F G))
  [ν.IsHaarMeasure] (s : Finset Places)

set_option hygiene false in
local notation "hG" => isConnectedReductive_generalLinear F (Fin n)
set_option hygiene false in
local notation "ω" => (adelicUnitaryDeterminant F n detChar hdetChar).toMonoidHom
set_option hygiene false in
local notation "hΓ" => adelicUnitaryDeterminant_trivial_positiveRational F n detChar hdetChar T i I e
set_option hygiene false in
local notation "hω" => (adelicUnitaryDeterminant F n detChar hdetChar).continuous
set_option hygiene false in
local notation "hN" => adelicUnitaryDeterminant_trivial_radical F n detChar hdetChar hPD
set_option hygiene false in
local notation "Spectra" => GeneralLinearCharacterCuspidalSpectra F n hPD T i hi I e hc ω hΓ hω hN
set_option hygiene false in
local notation "Factors" P => RestrictedCuspidalTraceFactors F G hPD hG T i hi I e hc U μ mInf ν P
set_option hygiene false in
local notation "J" => positiveQuotientCharacterMultiplier F G T i hi I e hc ω hΓ hω
set_option hygiene false in
local notation "Tail" => {p : Places // p ∉ s}
set_option hygiene false in
local notation "H[" p "]" => SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r
set_option hygiene false in
local notation "sph" => fun p : Tail => baseSpectralSphericalTest F r p.1
set_option hygiene false in
local notation "unit" => fun p : Places => TestFunction.characteristic (U p).isClopen (hUc p)
set_option hygiene false in
local notation "arch[" C "," b "," hb "]" =>
  integratedIsometricAction mInf (C).σ (C).archNorm (C).archMeas b hb
set_option hygiene false in
local notation "Tr[" C "," A "]" => fun p =>
  twistedDistribution (μ p) ((C).ρ p) ((C).admissible p) ((A) p).toLinearMap

set_option maxHeartbeats 4000000 in
/-- Outside a level containing the ramification of the determinant character, spherical
insertions multiply the term on each everywhere spherical tail by its ordinary Hecke
eigenvalues. The index set and all local factors are uniform in the tests. -/
def GeneralLinearDeterminantSphericalExpansionStatement : Prop :=
  have := ‹ν.IsHaarMeasure›;
  mInf.IsHaarMeasure →
  detChar.HasPrescribedInfinityComponent 1 →
  (∀ p ∉ s, detChar.IsUnramifiedAt p) →
  ∃ D : Spectra, letI := D.complete
    let Fixed := {Q : D.summands // D.perm Q = Q}
    ∃ (C : ∀ Q : Fixed, Factors Q.val.val) (bad : Fixed → Finset Places)
      (A : ∀ Q p, (C Q).V p ≃ₗ[ℂ] (C Q).V p) (c : Fixed → ℂ),
    let Spherical := {Q : Fixed // ∀ p : Tail, fixedVectors ((C Q).ρ p.1) (U p.1).toSubgroup ≠ ⊥}
    ∃ χ : ∀ (_ : Spherical) (p : Tail), H[p] →ₐ[ℂ] ℂ,
      (∀ Q, (C Q).exceptional ⊆ bad Q ∧ c Q ≠ 0) ∧
      (∀ Q p g x,
        (C Q).ρ p g (A Q p x) = (ω (ofPlace F G (.inr p) g) : ℂ) • A Q p ((C Q).ρ p g x)) ∧
      (∀ Q p, p ∉ bad Q → ∀ x ∈ fixedVectors ((C Q).ρ p) (U p).toSubgroup, A Q p x = x) ∧
      (∀ (Q : Spherical) (p : Tail) (h : H[p]),
          Character.distribution (μ p.1) ((C Q.1).ρ p.1) ((C Q.1).admissible p.1)
          (sph p h) = χ Q p h) ∧
      (∀ (Q : Spherical) (p : Tail) (h : H[p]),
        ‖χ Q p h‖ ≤ ∫ x, ‖h x‖ ∂(sphericalHaar (CompletionPadic.padicField p.1) r)) ∧
      (∀ (Q : Spherical) (p : Tail) (h : H[p]), χ Q p (star h) = starRingEnd ℂ (χ Q p h)) ∧
      ∀ (b : InfiniteAdelicGroupPoints F G → ℂ) (hb : Integrable b mInf),
        (∀ Q, IsTraceClass arch[C Q, b, hb]) →
        ∀ (fixed : ∀ p : Places, SchwartzBruhat (Gp p)) (t : Finset Tail) (h : ∀ p : Tail, H[p]),
          let level := restrictedSphericalLevel F s t
          let f := restrictedSphericalFiniteTests F U hUc s sph fixed t h
          ∀ (hf : Integrable (restrictedSpectralTest F level U b f) ν),
            let R := haarQuotientL2IntegratedAction F G T i hi I e hc ν _ hf
            IsTraceClass R → (∀ x, R x ∈ fullAEL2CuspidalSubmodule F G hPD hG T i hi I e hc) →
            HasSum (fun Q : Spherical =>
              (c Q.1 * operatorTrace (E := (C Q.1).H) arch[C Q.1, b, hb] *
                ∏ p ∈ s ∪ bad Q.1, Tr[C Q.1, A Q.1] p
                  (paddedSphericalTests s fixed unit sph ∅ (fun _ => 1) p)) *
                ∏ p ∈ t, χ Q p (h p))
              (operatorTrace (R ∘L (J).toContinuousLinearEquiv.toContinuousLinearMap))

set_option maxHeartbeats 18000000 in
set_option synthInstance.maxHeartbeats 650000 in
theorem generalLinearDeterminantSphericalExpansion :
    GeneralLinearDeterminantSphericalExpansionStatement F r detChar hdetChar hPD T i hi I e hc mInf ν s := by
  classical
  intro hHaar hInf hUnram
  let := hHaar
  obtain ⟨D, C, bad, A, c, hbad, hcov, hfix, hExpand⟩ :=
    generalLinearDeterminantCuspidalSpectralExpansion F n detChar hdetChar hPD T i hi I e hc
      U μ mInf ν hUc hHaar hInf (isUniformlyIntegral_glIntegralFamily F n)
      (eventually_baseSpectralIntegral F n)
      (Filter.Eventually.of_forall (baseSpectralFiniteHaar_self F n))
  let := D.complete
  let Fixed := {Q : D.summands // D.perm Q = Q}
  let Spherical : Set Fixed := {Q | ∀ p : Tail, fixedVectors ((C Q).ρ p.1) (U p.1).toSubgroup ≠ ⊥}
  have hLocal (Q : Fixed) (p : Tail) :=
    baseSpectralCharacterTwistedTrace F r p.1 ((C Q).ρ p.1) ((C Q).admissible p.1)
      (A Q p.1).toLinearMap ((C Q).irreducible p.1)
      (RestrictedCuspidalTraceFactors.isUnitarizable _ _ _ _ _ _ _ _ _ _ (C Q) p.1)
      (fun g => (ω (ofPlace F G (.inr p.1) g) : ℂ)) (hcov Q p.1)
      (adelicUnitaryDeterminant_ofPlace_eq_one_of_isUnramifiedAt F r p.1 detChar hdetChar (hUnram p.1 p.2))
  choose χ hOrd hBound hStar hRatio using
    fun (Q : Spherical) (p : Tail) => (hLocal Q.1 p).1 (Q.2 p)
  refine ⟨D, C, bad, A, c, χ, hbad, hcov, hfix, hOrd, hBound, hStar, ?_⟩
  intro b hb hB fixed t h level f hf R hTC hRange
  let weight (Q : Fixed) (t' : Finset Tail) (h' : ∀ p : Tail, H[p]) :=
    (c Q * operatorTrace (E := (C Q).H) arch[C Q, b, hb]) *
      ∏ p ∈ s ∪ bad Q ∪ t'.map ⟨Subtype.val, Subtype.val_injective⟩,
        Tr[C Q, A Q] p (paddedSphericalTests s fixed unit sph t' h' p)
  have hFull : HasSum (fun Q => weight Q t h)
      (operatorTrace (R ∘L (J).toContinuousLinearEquiv.toContinuousLinearMap)) := by
    refine (hExpand level b hb hB f hf hTC hRange).congr_fun fun Q => ?_
    unfold weight
    apply congrArg ((c Q * operatorTrace (E := (C Q).H) arch[C Q, b, hb]) * ·)
    exact (restrictedSphericalInsertion F U hUc s sph fixed (Tr[C Q, A Q]) (bad Q) t h).symm
  have hunit (Q : Fixed) (p : Places) (hp : p ∉ bad Q) : Tr[C Q, A Q] p (unit p) = 1 := by
    obtain ⟨hm, hdim⟩ := (C Q).unitFixedLine p (fun hp' => hp ((hbad Q).1 hp'))
    rw [twistedDistribution_characteristic_of_fixes (μ p) (U p) (hUc p) ((C Q).ρ p)
      ((C Q).admissible p) hm _ (hfix Q p hp), hdim, Nat.cast_one]
  have hzero (Q : Fixed) (hQ : Q ∉ Spherical) : weight Q t h = 0 := by
    change ¬ ∀ p : Tail, fixedVectors ((C Q).ρ p.1) (U p.1).toSubgroup ≠ ⊥ at hQ
    push Not at hQ
    obtain ⟨p, hp⟩ := hQ
    have hz := (hLocal Q p).2 hp
    have hu : Tr[C Q, A Q] p.1 (unit p.1) = 0 :=
      (congrArg (Tr[C Q, A Q] p.1) (baseSpectralSphericalTest_one F r p.1)).symm.trans (hz 1)
    have he : p.1 ∈ bad Q := by
      by_contra he
      exact zero_ne_one (hu.symm.trans (hunit Q p.1 he))
    exact paddedSphericalTrace_eq_zero_of_place s fixed unit sph (bad Q) (Tr[C Q, A Q])
      _ (weight Q t h) t h rfl p he hu (hz (h p))
  refine (hasSum_restrict_summands Spherical hFull hzero).congr_fun fun Q => ?_
  let : ∀ p : Tail, One (H[p]) := fun _ => inferInstance
  have hw := paddedSphericalTraceWeights s fixed unit sph (fun p h' => χ Q p h') (bad Q.1)
    (Tr[C Q.1, A Q.1]) (c Q.1 * operatorTrace (E := (C Q.1).H) arch[C Q.1, b, hb])
    (weight Q.1) (fun p hp => hunit Q.1 p (fun he => hp (Finset.mem_union_right s he)))
    (fun p h' => by simpa only [baseSpectralSphericalTest_one] using hRatio Q p h')
    (fun _ _ => rfl) t h
  simpa only [weight, Finset.map_empty, Finset.union_empty] using hw.symm

end Langlands.TraceFormula
