import Langlands.Automorphic.CuspidalAdmissible.Existence
import Langlands.Automorphic.CuspidalOperatorMultiplicityOneProof
import Langlands.Automorphic.CuspidalPresentationUniverse
import Langlands.Automorphic.GeneralLinearCuspidalMultiplicityOneReduction
import Langlands.Automorphic.GeneralLinearCuspidalSummandRealizationProof
import Langlands.Automorphic.PresentedLocalComponentHilbertOccurrence
import Langlands.TraceFormula.RestrictedCuspidalTraceFactors

/-! # Presentations of factored general linear cuspidal summands -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open Langlands.Analysis
open Langlands.Automorphic Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

universe u uV

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000

variable (F : Type u) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] (r : ℕ)

set_option hygiene false in
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)
set_option hygiene false in
local notation "hG" => isConnectedReductive_generalLinear F (Fin (r + 1))
set_option hygiene false in
local notation "Places" => Langlands.Global.FinitePlace F
set_option hygiene false in
local notation "Gv" p => PlaceGroupPoints F G (.inr p)

private local instance factoredPresentationsAffine : IsAffine (G).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin (r + 1)) (CommRingCat.of F)
private local instance factoredPresentationsSmooth : Smooth (G).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin (r + 1)) (CommRingCat.of F)
private local instance factoredPresentationsRationalGroup (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
private local instance factoredPresentationsContinuousGroup (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
private local instance factoredPresentationsSmoothGroup (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
private local instance factoredPresentationsFormsGroup (n : ℕ) :
    AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
private local instance factoredPresentationsLocalGroup {p : Places} (A : LocalRealization F (r + 1) p) :
    AddCommGroup A.Space := Submodule.addCommGroup _

variable (hPD : ParabolicDynamicStatement.{u})
  (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I) (hc : IsCentral i)
  [(Measure.haar : Measure (normOneSubgroup F G)).IsMulRightInvariant]
  [∀ p : Places, MeasurableSpace (Gv p)] [∀ p : Places, BorelSpace (Gv p)]
  [∀ p : Places, LocallyCompactSpace (Gv p)] [∀ p : Places, TotallyDisconnectedSpace (Gv p)]
  (U : ∀ p : Places, OpenSubgroup (Gv p)) (m : ∀ p : Places, Measure (Gv p))
  [∀ p, (m p).IsHaarMeasure] (mInf : Measure (InfiniteAdelicGroupPoints F G))
  (ν : Measure (AdelicGroupPoints F G))

set_option hygiene false in
local notation "S" => fullAEL2CuspidalSubmodule F G hPD hG T i hi I e hc
set_option hygiene false in
local notation "π" => fullAEL2CuspidalBoundedRightAction F G hPD hG T i hi I e hc
set_option hygiene false in
local notation "Factors" P => RestrictedCuspidalTraceFactors F G hPD hG T i hi I e hc U m mInf ν P

set_option maxHeartbeats 2200000 in
/-- Factored irreducible cuspidal summands have distinct arithmetic realizations. Their
presented local components are equivalent to the supplied factors on the scheme groups. -/
def GeneralLinearFactoredCuspidalPresentationsStatement : Prop :=
  ∀ (D : Set (Submodule ℂ S)) (complete : ∀ Q : D, CompleteSpace Q.val), letI := complete
    ∀ C : ∀ Q : D, Factors Q.val,
    (∀ Q ∈ D, IsIrreducibleClosedSummand π Q) →
    ∃ (R : D → CuspidalOperatorRealization F r)
      (P : ∀ Q : D, CuspidalSpectralPresentation.{u,uV} (R Q))
      (Φ : ∀ Q : D, (R Q).Space →ₗ[ℂ] S),
      Function.Injective (fun Q => (R Q).isoClass) ∧
      (∀ Q f, IsGeneralLinearFormClass F r T i (Φ Q f).val ((R Q).realization.toContinuous f)) ∧
      (∀ Q, (LinearMap.range (Φ Q)).topologicalClosure = Q.val) ∧
      ∀ Q p, ((P Q).localComponent p).IsIrreducible ∧ ((P Q).localComponent p).IsAdmissible ∧
        Nonempty ((localRealizationPlaceRepresentation ((P Q).localComponent p)).Equiv ((C Q).ρ p))

set_option maxHeartbeats 12000000 in
set_option synthInstance.maxHeartbeats 650000 in
theorem generalLinearFactoredCuspidalPresentations :
    GeneralLinearFactoredCuspidalPresentationsStatement.{u,uV} F r hPD T i hi I e hc U m mInf ν := by
  classical
  intro D complete C hD
  let := complete
  choose R Φ hForms hClosure using fun Q : D =>
    generalLinearCuspidalSummandRealization F r hPD T i hi I e hc Q.val (hD Q Q.2)
  choose P₀ hP₀ using fun Q : D =>
    (cuspidalIrreducibleAdmissibleFiniteSliceExistence F r (R Q)).elim fun A hA =>
      (R Q).exists_presentation_of_finiteSlice A hA.1 hA.2
  choose P hP using fun Q : D =>
    CuspidalSpectralPresentation.exists_small.{u,u,uV} (P₀ Q) (hP₀ Q)
  refine ⟨R, P, Φ, ?_, hForms, hClosure, ?_⟩
  · intro Q Q' h
    have hR := cuspidalOperatorMultiplicityOne F r (R Q) (R Q')
      (((R Q).isoClass_eq_iff (R Q')).mp h)
    have heq := GeneralLinearCuspidalMultiplicityOne.range_eq_of_realization_eq F T i S
      (R Q) (R Q') hR (Φ Q) (Φ Q') (hForms Q) (hForms Q')
    exact Subtype.ext ((hClosure Q).symm.trans ((congrArg Submodule.topologicalClosure heq).trans
      (hClosure Q')))
  · intro Q p
    refine ⟨(hP Q p).1, (hP Q p).2, ?_⟩
    obtain ⟨j, hj, hjQ, hjCov⟩ := (C Q).localOccurrence p
    have hRange : LinearMap.range (Φ Q) ≤ Q.val := (hClosure Q) ▸ Submodule.le_topologicalClosure _
    exact presentedLocalComponentEquivOfHilbertOccurrence F r hPD T i hi I e hc Q.val
      (hD Q Q.2).2.2.1 (hD Q Q.2).2.2.2 (R Q) (Φ Q) (hForms Q) hRange (P Q) p
      (hP Q p).1 ((C Q).ρ p) ((C Q).admissible p) ((C Q).irreducible p) j hj hjQ hjCov

end Langlands.TraceFormula
