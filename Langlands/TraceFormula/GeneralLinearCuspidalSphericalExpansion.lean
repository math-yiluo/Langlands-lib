import Langlands.Automorphic.GeneralLinearFullAEL2CuspidalCompactnessProof
import Langlands.Automorphic.GroupSchemeFullAEL2CuspidalDecompositionProof
import Langlands.TraceFormula.CyclicScalarSphericalInsertion
import Langlands.TraceFormula.CyclicScalarSummandSphericalCharacters
import Langlands.TraceFormula.GroupSchemeCuspidalRestrictedTraceFactorizationProof
import Langlands.TraceFormula.GroupSchemeTwistedCuspidalSpectralExpansionProof
import Langlands.TraceFormula.RestrictedSphericalInsertion

/-! # Spherical insertions in ordinary cuspidal traces -/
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

variable (hPD : ParabolicDynamicStatement.{u})
  (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I) (hc : IsCentral i)
  [(Measure.haar : Measure (normOneSubgroup F G)).IsMulRightInvariant]
  (mInf : Measure (InfiniteAdelicGroupPoints F G)) (ν : Measure (AdelicGroupPoints F G))
  [ν.IsHaarMeasure] (s : Finset Places)

set_option hygiene false in
local notation "hG" => isConnectedReductive_generalLinear F (Fin n)
set_option hygiene false in
local notation "S" => fullAEL2CuspidalSubmodule F G hPD hG T i hi I e hc
set_option hygiene false in
local notation "π" => fullAEL2CuspidalBoundedRightAction F G hPD hG T i hi I e hc
set_option hygiene false in
local notation "Factors" P => RestrictedCuspidalTraceFactors F G hPD hG T i hi I e hc U μ mInf ν P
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
local notation "Tr[" C "]" => fun p => Character.distribution (μ p) ((C).ρ p) ((C).admissible p)

set_option maxHeartbeats 4000000 in
/-- The cuspidal trace admits a uniform expansion over the summands with nonzero
integral fixed spaces outside the fixed level. Inserting a spherical test multiplies
each summand's unit-tail weight by its local spherical eigenvalue. -/
def GeneralLinearCuspidalSphericalExpansionStatement : Prop :=
  have := ‹ν.IsHaarMeasure›;
  mInf.IsHaarMeasure →
  ∃ (D : Set (Submodule ℂ S)) (complete : ∀ Q : D, CompleteSpace Q.val), letI := complete
    ∃ C : ∀ Q : D, Factors Q.val,
    let Spherical := {Q : D // ∀ p : Tail, fixedVectors ((C Q).ρ p.1) (U p.1).toSubgroup ≠ ⊥}
    ∃ χ : ∀ (_ : Spherical) (p : Tail), H[p] →ₐ[ℂ] ℂ,
      (∀ Q ∈ D, IsIrreducibleClosedSummand π Q) ∧
      IsHilbertSum ℂ (fun Q : D => Q.val) (fun Q : D => Q.val.subtypeₗᵢ) ∧
      (∀ (Q : Spherical) (p : Tail) (h : H[p]), Tr[C Q.1] p.1 (sph p h) = χ Q p h) ∧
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
            IsTraceClass R → (∀ x, R x ∈ S) →
            HasSum (fun Q : Spherical =>
              (((C Q.1).scale : ℂ) * operatorTrace (E := (C Q.1).H) arch[C Q.1, b, hb] *
                ∏ p ∈ s ∪ (C Q.1).exceptional, Tr[C Q.1] p
                  (paddedSphericalTests s fixed unit sph ∅ (fun _ => 1) p)) *
                ∏ p ∈ t, χ Q p (h p)) (operatorTrace R)

set_option maxHeartbeats 9500000 in
set_option synthInstance.maxHeartbeats 650000 in
theorem generalLinearCuspidalSphericalExpansion :
    GeneralLinearCuspidalSphericalExpansionStatement F r hPD T i hi I e hc mInf ν s := by
  classical
  intro hHaar
  let := hHaar
  obtain ⟨D, hD, hSum, -⟩ := groupSchemeFullAEL2CuspidalDecomposition F G hPD hG T i hi I e hc
    (generalLinearFullAEL2CuspidalCompactness F n hPD hG T i hi I e hc)
  let complete : ∀ Q : D, CompleteSpace Q.val := fun Q => (hD Q Q.2).2.1.completeSpace_coe
  let := complete
  let C (Q : D) : Factors Q.val :=
    (restrictedCuspidalTraceFactors F G hPD hG T i hi I e hc U μ mInf ν Q.val
      groupSchemeCuspidalRestrictedTraceFactorization hUc (isUniformlyIntegral_glIntegralFamily F n)
      (eventually_baseSpectralIntegral F n) (Filter.Eventually.of_forall (baseSpectralFiniteHaar_self F n))
      (hD Q Q.2)).choose
  let Spherical : Set D := {Q | ∀ p : Tail, fixedVectors ((C Q).ρ p.1) (U p.1).toSubgroup ≠ ⊥}
  have hLocal (Q : Spherical) (p : Tail) :=
    baseSpectralSphericalCharacter F r p.1 ((C Q.1).ρ p.1) ((C Q.1).admissible p.1)
      ((C Q.1).irreducible p.1)
      (RestrictedCuspidalTraceFactors.isUnitarizable _ _ _ _ _ _ _ _ _ _ (C Q.1) p.1) (Q.2 p)
  choose χ hOrd hBound hStar using hLocal
  refine ⟨D, complete, C, χ, hD, hSum, hOrd, hBound, hStar, ?_⟩
  intro b hb hB fixed t h level f hf R hTC hRange
  let weight (Q : D) (t' : Finset Tail) (h' : ∀ p : Tail, H[p]) :=
    ((C Q).scale : ℂ) * operatorTrace (E := (C Q).H) arch[C Q, b, hb] *
      ∏ p ∈ s ∪ (C Q).exceptional ∪ t'.map ⟨Subtype.val, Subtype.val_injective⟩,
        Tr[C Q] p (paddedSphericalTests s fixed unit sph t' h' p)
  obtain ⟨hCompress, -, hExpand⟩ :=
    (groupSchemeTwistedCuspidalSpectralExpansion F G hPD hG T i hi I e hc ν _ hf hTC hRange).1.2.2
      D hSum
  have hFull : HasSum (fun Q => weight Q t h) (operatorTrace R) := by
    refine hExpand.congr_fun fun Q => ?_
    let level' := level ∪ (C Q).exceptional
    let f' : ∀ p : level', SchwartzBruhat (Gp p.1) := padRestrictedFiniteTests F U hUc f
    have hEq : restrictedSpectralTest F level' U b f' = restrictedSpectralTest F level U b f :=
      restrictedSpectralTest_pad F U hUc Finset.subset_union_left b f
    have hf' : Integrable (restrictedSpectralTest F level' U b f') ν := hEq.symm ▸ hf
    have hR : fullAEL2CuspidalIntegratedAction F G hPD hG T i hi I e hc ν _ hf' =
        fullAEL2CuspidalIntegratedAction F G hPD hG T i hi I e hc ν _ hf := by congr 1
    have hComp' : IsTraceClass (E := Q.val) (Q.val.orthogonalProjectionOnto ∘L
        fullAEL2CuspidalIntegratedAction F G hPD hG T i hi I e hc ν _ hf' ∘L Q.val.subtypeL) := by
      rw [hR]
      exact hCompress Q
    have hTrace := (C Q).trace_eq level' Finset.subset_union_right b hb (hB Q) f' hf' hComp'
    rw [hR] at hTrace
    refine Eq.trans ?_ hTrace.symm
    unfold weight
    apply congrArg (((C Q).scale : ℂ) * operatorTrace (E := (C Q).H) arch[C Q, b, hb] * ·)
    exact (restrictedSphericalInsertion F U hUc s sph fixed (Tr[C Q]) (C Q).exceptional t h).symm
  have hunit (Q : D) (p : Places) (hp : p ∉ (C Q).exceptional) : Tr[C Q] p (unit p) = 1 := by
    obtain ⟨hm, hdim⟩ := (C Q).unitFixedLine p hp
    rw [distribution_characteristic_of_mass_one (μ p) (U p) (hUc p) ((C Q).ρ p)
      ((C Q).admissible p) hm, hdim, Nat.cast_one]
  have hzero (Q : D) (hQ : Q ∉ Spherical) : weight Q t h = 0 := by
    change ¬ ∀ p : Tail, fixedVectors ((C Q).ρ p.1) (U p.1).toSubgroup ≠ ⊥ at hQ
    push Not at hQ
    obtain ⟨p, hp⟩ := hQ
    have hz := distribution_baseSpectralSphericalTest_eq_zero F r p.1 ((C Q).ρ p.1)
      ((C Q).admissible p.1) hp
    have hu : Tr[C Q] p.1 (unit p.1) = 0 :=
      (congrArg (Tr[C Q] p.1) (baseSpectralSphericalTest_one F r p.1)).symm.trans (hz 1)
    have he : p.1 ∈ (C Q).exceptional := by
      by_contra he
      exact zero_ne_one (hu.symm.trans (hunit Q p.1 he))
    exact paddedSphericalTrace_eq_zero_of_place s fixed unit sph (C Q).exceptional (Tr[C Q])
      _ (weight Q t h) t h rfl p he hu (hz (h p))
  refine (hasSum_restrict_summands Spherical hFull hzero).congr_fun fun Q => ?_
  let : ∀ p : Tail, One (H[p]) := fun _ => inferInstance
  have hRatio (p : Tail) (h' : H[p]) :
      Tr[C Q.1] p.1 (sph p h') = Tr[C Q.1] p.1 (unit p.1) * χ Q p h' := by
    have hone : Tr[C Q.1] p.1 (unit p.1) = 1 := by
      simpa only [baseSpectralSphericalTest_one, map_one] using hOrd Q p 1
    rw [hone, one_mul]
    exact hOrd Q p h'
  have hw := paddedSphericalTraceWeights s fixed unit sph (fun p h' => χ Q p h') (C Q.1).exceptional
    (Tr[C Q.1]) (((C Q.1).scale : ℂ) * operatorTrace (E := (C Q.1).H) arch[C Q.1, b, hb])
    (weight Q.1) (fun p hp => hunit Q.1 p (fun he => hp (Finset.mem_union_right s he)))
    hRatio (fun _ _ => rfl) t h
  simpa only [weight, Finset.map_empty, Finset.union_empty] using hw.symm

end Langlands.TraceFormula
