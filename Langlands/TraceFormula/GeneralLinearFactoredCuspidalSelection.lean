import Langlands.Automorphic.PresentedLocalComponentHilbertOccurrence
import Langlands.Global.Factors.CuspidalStrongMultiplicityOneProof
import Langlands.Representation.Tensor.ProductFiltration
import Langlands.TraceFormula.GeneralLinearCuspidalSummandSelection
import Langlands.TraceFormula.RestrictedCuspidalTraceFactors

/-! # Arithmetic identification of a selected ordinary cuspidal summand -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open Langlands.Analysis Langlands.Automorphic Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.Global.CuspidalPairPoles Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.QuotientIntegration
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.TraceFormula

open WeilGeneralLinearCuspidalTransport

universe u uV

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000

private local instance (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
private local instance (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
private local instance (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
private local instance (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _

variable (F : Type u) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] (r : ℕ)

private local instance {F : Type u} [Field F] [NumberField F] {n : ℕ} {p : FinitePlace F}
    (A : LocalRealization F n p) : AddCommGroup A.Space := Submodule.addCommGroup _

set_option hygiene false in
local notation "G" => cyclicBaseGroup F (r + 1)
set_option hygiene false in
local notation "Z" => Gm (Spec (CommRingCat.of F))
set_option hygiene false in
local notation "z" => GroupScheme.GeneralLinear.scalarTorus (Fin (r + 1)) (CommRingCat.of F)
set_option hygiene false in
local notation "zIso" => splitTorus.gmIso (Spec (CommRingCat.of F))
set_option hygiene false in
local notation "hG" => isConnectedReductive_generalLinear F (Fin (r + 1))
set_option hygiene false in
local notation "hi" => scalarCharacter_injective F r
set_option hygiene false in
local notation "hc" => scalar_isCentral F r

private local instance : IsAffine (G).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin (r + 1)) (CommRingCat.of F)
private local instance : Smooth (G).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin (r + 1)) (CommRingCat.of F)
private local instance : (characterRestrict z).range.FiniteIndex := scalarCharacter_finiteIndex F r
private local instance : (Measure.haar : Measure (normOneSubgroup F G)).IsMulRightInvariant :=
  normOneHaarRightInvariant F G (hG).smooth (hG).connectedSpace

set_option hygiene false in
local notation "S" => fullAEL2CuspidalSubmodule F G parabolicDynamic hG Z z hi PUnit zIso hc
set_option hygiene false in
local notation "π" => fullAEL2CuspidalBoundedRightAction F G parabolicDynamic hG Z z hi PUnit zIso hc

open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents localClass)

set_option hygiene false in
local notation "Gp" p => PlaceGroupPoints F G (.inr p)

variable [∀ p : FinitePlace F, MeasurableSpace (Gp p)] [∀ p : FinitePlace F, BorelSpace (Gp p)]
  [∀ p : FinitePlace F, LocallyCompactSpace (Gp p)]
  [∀ p : FinitePlace F, TotallyDisconnectedSpace (Gp p)]
  (U : ∀ p : FinitePlace F, OpenSubgroup (Gp p)) (m : ∀ p : FinitePlace F, Measure (Gp p))
  [∀ p, (m p).IsHaarMeasure] (mInf : Measure (InfiniteAdelicGroupPoints F G))
  (ν : Measure (AdelicGroupPoints F G))

set_option hygiene false in
local notation "Factors" Q => RestrictedCuspidalTraceFactors F G parabolicDynamic hG
  Z z hi PUnit zIso hc U m mInf ν Q

set_option maxHeartbeats 4000000 in
/-- A split-centre-trivial cuspidal realization occurs in the complete ordinary decomposition
with its given arithmetic class and with its presented local components. -/
def GeneralLinearFactoredCuspidalSelectionStatement : Prop :=
  ∀ (D : Set (Submodule ℂ S)) (complete : ∀ Q : D, CompleteSpace Q.val), letI := complete
    ∀ C : ∀ Q : D, Factors Q.val,
    (∀ Q ∈ D, IsIrreducibleClosedSummand π Q) →
    IsHilbertSum ℂ (fun Q : D => Q.val) (fun Q : D => Q.val.subtypeₗᵢ) →
    ∀ (R : D → CuspidalOperatorRealization F r)
      (P : ∀ Q : D, CuspidalSpectralPresentation.{u,uV} (R Q)),
      (∀ Q p, ((P Q).localComponent p).IsIrreducible ∧ ((P Q).localComponent p).IsAdmissible ∧
        Nonempty ((localRealizationPlaceRepresentation ((P Q).localComponent p)).Equiv ((C Q).ρ p))) →
      ∀ (T₀ : CuspidalOperatorRealization F r) (P₀ : CuspidalSpectralPresentation.{u,uV} T₀),
        IsTrivialOnSplitCentre T₀ → HasIrreducibleAdmissibleComponents P₀ →
        ∃ Q : D, T₀.isoClass = (R Q).isoClass ∧
          ∀ p, Nonempty ((localRealizationPlaceRepresentation (P₀.localComponent p)).Equiv ((C Q).ρ p))

set_option maxHeartbeats 16000000 in
set_option synthInstance.maxHeartbeats 650000 in
theorem generalLinearFactoredCuspidalSelection :
    GeneralLinearFactoredCuspidalSelectionStatement.{u,uV} F r U m mInf ν := by
  intro D complete C hD hSum R P hP T₀ P₀ hsplit hlocal
  let := complete
  obtain ⟨Q, Φ, hΦ, hClosure⟩ := generalLinearCuspidalSummandSelection F r D complete hD hSum T₀ hsplit
  have hRange : LinearMap.range Φ ≤ Q.val := hClosure ▸ Submodule.le_topologicalClosure _
  have he (p : FinitePlace F) :
      Nonempty ((localRealizationPlaceRepresentation (P₀.localComponent p)).Equiv ((C Q).ρ p)) := by
    obtain ⟨j, hj, hjQ, hjCov⟩ := (C Q).localOccurrence p
    exact presentedLocalComponentEquivOfHilbertOccurrence F r parabolicDynamic Z z hi PUnit zIso hc
      Q.val (hD Q Q.2).2.2.1 (hD Q Q.2).2.2.2 T₀ Φ hΦ hRange P₀ p (hlocal p).1
      ((C Q).ρ p) ((C Q).admissible p) ((C Q).irreducible p) j hj hjQ hjCov
  refine ⟨Q, ?_, he⟩
  apply cuspidalStrongMultiplicityOne F r T₀ (R Q) P₀ (P Q) hlocal
    (fun p => ⟨(hP Q p).1, (hP Q p).2.1⟩) ∅
  intro p _
  obtain ⟨e⟩ := he p
  obtain ⟨f⟩ := (hP Q p).2.2
  apply ((P₀.localComponent p).padicClass_eq_iff ((P Q).localComponent p)
    (hlocal p).1 (hlocal p).2 (hP Q p).1 (hP Q p).2.1).mpr
  let d : (Gp p) ≃* FiniteLocalGL F (r + 1) p := (localGLHomeomorph F (r + 1) (.inr p)).toMulEquiv
  let A := (P₀.localComponent p).representation
  let B := ((P Q).localComponent p).representation
  let E : Representation.Equiv (A.comp d.toMonoidHom) (B.comp d.toMonoidHom) := e.trans f.symm
  exact ⟨((FiniteTensorFiltration.compSymmComp A d).symm.trans
    (FiniteTensorFiltration.compCongr E d.symm.toMonoidHom)).trans
      (FiniteTensorFiltration.compSymmComp B d)⟩

end Langlands.TraceFormula
