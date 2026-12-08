import Langlands.Automorphic.OperatorArithmeticTransportClasses
import Langlands.Representation.Category.ClassInvariants
import Langlands.Representation.CuspidalSupport.GroupTransport
import Langlands.TraceFormula.CyclicInductionFactoredSpectralLevel
import Langlands.TraceFormula.GeneralLinearFactoredCuspidalPresentations
import Langlands.TraceFormula.GeneralLinearFactoredCuspidalSelection

/-! # The inducing orbit in the ordinary spherical spectrum -/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Analysis
open Langlands.Automorphic Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global hiding InfinitePlace
open Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.Global.CuspidalPairPoles Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open CuspidalOperatorRealization (IsoClass)
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)

namespace Langlands.TraceFormula

open CyclicInductionFactored WeilGeneralLinearCuspidalTransport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000

private local instance (L : Type u) [Field L] [NumberField L] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions L n) := Submodule.addCommGroup _
private local instance (L : Type u) [Field L] [NumberField L] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions L n) := Submodule.addCommGroup _
private local instance (L : Type u) [Field L] [NumberField L] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions L n) := Submodule.addCommGroup _
private local instance (L : Type u) [Field L] [NumberField L] (n : ℕ) :
    AddCommGroup (AutomorphicForms L n) := Submodule.addCommGroup _
private local instance {L : Type u} [Field L] [NumberField L] {n : ℕ} {p : FinitePlace L}
    (A : LocalRealization L n p) : AddCommGroup A.Space := Submodule.addCommGroup _

variable {K : Type v} [Field K] (L : Type u) [Field L] [NumberField L]
  [CompactSpace (AdeleQuotient L)] [Algebra K L] (σ : L ≃ₐ[K] L) (d m : ℕ)

set_option maxHeartbeats 2600000 in
/-- The powers of the cyclic arithmetic pullback have split-centre-trivial
realizations with irreducible admissible presentations. -/
def CyclicInductionOrbitPresentationsStatement : Prop :=
  ∀ (T : CuspidalOperatorRealization L m), IsTrivialOnSplitCentre T →
    ∃ (R : Fin d → CuspidalOperatorRealization L m)
      (P : ∀ j, CuspidalSpectralPresentation.{u,w} (R j)),
      (∀ j : Fin d, T.isoClass.IsGaloisConjugate ((σ ^ (j : ℕ))⁻¹) (R j).isoClass) ∧
      (∀ j, IsTrivialOnSplitCentre (R j)) ∧ ∀ j, HasIrreducibleAdmissibleComponents (P j)

set_option maxHeartbeats 5500000 in
theorem cyclicInductionOrbitPresentations :
    CyclicInductionOrbitPresentationsStatement.{u,v,w} L σ d m := by
  intro T hT
  let R (j : Fin d) : CuspidalOperatorRealization L m :=
    T.arithmeticComap (σ ^ (j : ℕ)).toRingEquiv
  have hex (j : Fin d) := (cuspidalIrreducibleAdmissibleFiniteSliceExistence L m (R j)).elim
    fun A hA => (R j).exists_presentation_of_finiteSlice A hA.1 hA.2
  choose P₀ hP₀ using hex
  choose P hP using fun j => CuspidalSpectralPresentation.exists_small.{u,u,w} (P₀ j) (hP₀ j)
  refine ⟨R, P, ?_, ?_, hP⟩
  · intro j
    apply (IsoClass.isGaloisConjugate_iff _ _ _).mpr
    rfl
  · exact fun j => isTrivialOnSplitCentre_arithmeticComap L m T hT (σ ^ (j : ℕ)).toRingEquiv

section Spherical

attribute [local instance] factoredSpectralAffine factoredSpectralSmooth factoredSpectralMeasurable
  factoredSpectralBorel factoredSpectralLocallyCompact factoredSpectralTotallyDisconnected
  factoredSpectralHaar

set_option hygiene false in local notation "n" => (m + 1)
set_option hygiene false in local notation "G" => cyclicBaseGroup L n
set_option hygiene false in local notation "Z" => Gm (Spec (CommRingCat.of L))
set_option hygiene false in local notation "z" =>
  GroupScheme.GeneralLinear.scalarTorus (Fin n) (CommRingCat.of L)
set_option hygiene false in local notation "hi" => scalarCharacter_injective L m
set_option hygiene false in local notation "zIso" => splitTorus.gmIso (Spec (CommRingCat.of L))
set_option hygiene false in local notation "hc" => scalar_isCentral L m
set_option hygiene false in local notation "hG" => isConnectedReductive_generalLinear L (Fin n)
set_option hygiene false in local notation "U" => baseSpectralIntegralSubgroup L n
set_option hygiene false in local notation "μ" => baseSpectralFiniteHaar L n

private local instance : (characterRestrict z).range.FiniteIndex := scalarCharacter_finiteIndex L m
private local instance : (Measure.haar : Measure (normOneSubgroup L G)).IsMulRightInvariant :=
  normOneHaarRightInvariant L G (hG).smooth (hG).connectedSpace

set_option hygiene false in local notation "S" =>
  fullAEL2CuspidalSubmodule L G parabolicDynamic hG Z z hi PUnit zIso hc
set_option hygiene false in local notation "π" =>
  fullAEL2CuspidalBoundedRightAction L G parabolicDynamic hG Z z hi PUnit zIso hc

variable (mInf : Measure (InfiniteAdelicGroupPoints L G))
  (ν : Measure (AdelicGroupPoints L G))

set_option hygiene false in local notation "Factors" Q =>
  RestrictedCuspidalTraceFactors L G parabolicDynamic hG Z z hi PUnit zIso hc U μ mInf ν Q

set_option maxHeartbeats 6500000 in
/-- Presented members of the inducing orbit occur among the ordinary summands spherical
outside any level containing their presentation exceptions. -/
def CyclicInductionSelectSphericalOrbitStatement : Prop :=
  ∀ (T : CuspidalOperatorRealization L m)
    (R : Fin d → CuspidalOperatorRealization L m)
    (P : ∀ j, CuspidalSpectralPresentation.{u,w} (R j)),
    (∀ j : Fin d, T.isoClass.IsGaloisConjugate ((σ ^ (j : ℕ))⁻¹) (R j).isoClass) →
    (∀ j, IsTrivialOnSplitCentre (R j)) → (∀ j, HasIrreducibleAdmissibleComponents (P j)) →
    ∀ (s : Finset (FinitePlace L)), (∀ j, (P j).exceptional ⊆ s) →
    ∀ (D : Set (Submodule ℂ S)) (complete : ∀ Q : D, CompleteSpace Q.val), letI := complete
    ∀ (C : ∀ Q : D, Factors Q.val),
    (∀ Q ∈ D, IsIrreducibleClosedSummand π Q) →
    IsHilbertSum ℂ (fun Q : D => Q.val) (fun Q : D => Q.val.subtypeₗᵢ) →
    ∀ (RD : D → CuspidalOperatorRealization L m)
      (PD : ∀ Q, CuspidalSpectralPresentation.{u,w} (RD Q)),
      (∀ Q p, ((PD Q).localComponent p).IsIrreducible ∧ ((PD Q).localComponent p).IsAdmissible ∧
        Nonempty ((localRealizationPlaceRepresentation ((PD Q).localComponent p)).Equiv ((C Q).ρ p))) →
      ∃ (o : Fin d → {Q : D // ∀ p : {p : FinitePlace L // p ∉ s},
          fixedVectors ((C Q).ρ p.1) (U p.1).toSubgroup ≠ ⊥}),
        (∀ j : Fin d, T.isoClass.IsGaloisConjugate ((σ ^ (j : ℕ))⁻¹) (RD (o j).1).isoClass) ∧
        ∀ j p, Nonempty ((localRealizationPlaceRepresentation ((P j).localComponent p)).Equiv
          ((C (o j).1).ρ p))

set_option maxHeartbeats 10000000 in
theorem cyclicInductionSelectSphericalOrbit :
    CyclicInductionSelectSphericalOrbitStatement.{u,v,w} L σ d m mInf ν := by
  classical
  intro T R P hConj hCentre hIA s hs D complete C hD hSum RD PD hPD
  let := complete
  have hExist (j : Fin d) := generalLinearFactoredCuspidalSelection L m U μ mInf ν
    D complete C hD hSum RD PD hPD (R j) (P j) (hCentre j) (hIA j)
  choose q hq hLoc using hExist
  have hSph (j : Fin d) (p : {p : FinitePlace L // p ∉ s}) :
      fixedVectors ((C (q j)).ρ p.1) (U p.1).toSubgroup ≠ ⊥ := by
    obtain ⟨e⟩ := hLoc j p.1
    apply (fixedVectors_ne_bot_iff_of_equiv e (U p.1).toSubgroup).mp
    let A := (P j).localComponent p.1
    let chart := (localGLHomeomorph L n (.inr p.1)).toMulEquiv
    change fixedVectors (A.representation.comp chart.toMonoidHom) (U p.1).toSubgroup ≠ ⊥
    rw [fixedVectors_comp_mulEquiv]
    have hIntegral : (U p.1).toSubgroup.comap chart.symm.toMonoidHom =
        (FiniteAdelicGL.localIntegral L n p.1).toSubgroup := by
      ext g
      change chart.symm g ∈ glIntegralSubgroup L n p.1 ↔ g ∈ FiniteAdelicGL.localIntegral L n p.1
      change chart (chart.symm g) ∈ FiniteAdelicGL.localIntegral L n p.1 ↔
        g ∈ FiniteAdelicGL.localIntegral L n p.1
      rw [MulEquiv.apply_symm_apply]
    rw [hIntegral, FiniteAdelicGL.localIntegral_eq_sphericalSubgroup L p.1 m]
    exact ((P j).hasSpectrum p.1 (fun hp => p.2 (hs j hp))).1
  refine ⟨fun j => ⟨q j, hSph j⟩, ?_, hLoc⟩
  intro j
  change T.isoClass.IsGaloisConjugate ((σ ^ (j : ℕ))⁻¹) (RD (q j)).isoClass
  rw [← hq j]
  exact hConj j

end Spherical

end Langlands.TraceFormula
