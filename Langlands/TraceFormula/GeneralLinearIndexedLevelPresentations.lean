import Langlands.TraceFormula.GeneralLinearFactoredLevelPresentations
import Langlands.TraceFormula.LocalFactorTraceCoordinates
import Langlands.BaseChange.KappaLift

/-! # Presentations of an indexed subfamily of cuspidal trace summands -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open Langlands.Analysis Langlands.BaseChange Langlands.Automorphic
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Unramified
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme Langlands.HarmonicAnalysis
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

universe u uV

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 300000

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
private local instance (rank : ℕ) : AddCommGroup (RationalInvariantFunctions F rank) :=
  Submodule.addCommGroup _
private local instance (rank : ℕ) : AddCommGroup (ContinuousRationalFunctions F rank) :=
  Submodule.addCommGroup _
private local instance (rank : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F rank) :=
  Submodule.addCommGroup _
private local instance (rank : ℕ) : AddCommGroup (AutomorphicForms F rank) :=
  Submodule.addCommGroup _
private local instance {p : Places} (A : LocalRealization F (r + 1) p) : AddCommGroup A.Space :=
  Submodule.addCommGroup _

section Presentations

variable [CompactSpace (AdeleQuotient F)] (hPD : ParabolicDynamicStatement.{u})
  (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I) (hc : IsCentral i)
  [(Measure.haar : Measure (normOneSubgroup F G)).IsMulRightInvariant]
  (mInf : Measure (InfiniteAdelicGroupPoints F G)) (ν : Measure (AdelicGroupPoints F G))
  (s : Finset Places)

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

universe uJ

set_option maxHeartbeats 3300000 in
/-- Present the factored subfamily indexed by an injection into the set of
closed summands, retaining its original indices and spherical characters. -/
def GeneralLinearIndexedLevelPresentationsStatement : Prop :=
  ∀ (D : Set (Submodule ℂ S)) (complete : ∀ Q : D, CompleteSpace Q.val), letI := complete
    (∀ Q ∈ D, IsIrreducibleClosedSummand π Q) →
    ∀ (J : Type uJ) (incl : J ↪ D) (C : ∀ j : J, Factors (incl j).val)
      (χ : J → (p : Tail) → SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r →ₐ[ℂ] ℂ),
      (∀ j (p : Tail) h, Character.distribution (μ p.1) ((C j).ρ p.1) ((C j).admissible p.1)
        (baseSpectralSphericalTest F r p.1 h) = χ j p h) →
      ∃ (R : J → CuspidalOperatorRealization F r)
        (P : ∀ j, CuspidalSpectralPresentation.{u, uV} (R j)),
        Function.Injective (fun j => (R j).isoClass) ∧
        (∀ j, HasUnitaryCentralCharacter (R j)) ∧
        (∀ j p, ((P j).localComponent p).IsIrreducible ∧ ((P j).localComponent p).IsAdmissible ∧
          Nonempty ((localRealizationPlaceRepresentation ((P j).localComponent p)).Equiv ((C j).ρ p))) ∧
        (∀ j, (P j).spectralSystem.exceptional = s) ∧
        ∀ j (p : Tail) (hp : p.1 ∉ (P j).spectralSystem.exceptional),
          IsSatakeCharacter (CompletionPadic.padicField p.1) r ((P j).spectralSystem.eigenvalues p.1 hp) (χ j p)

set_option maxHeartbeats 6500000 in
theorem generalLinearIndexedLevelPresentations :
    GeneralLinearIndexedLevelPresentationsStatement.{u, uV, uJ} F r hPD T i hi I e hc mInf ν s := by
  intro D complete hD J incl C χ hχ
  let k : J → Submodule ℂ S := fun j => (incl j).val
  let D' := Set.range k
  let enc : J ≃ D' := Equiv.ofInjective k (Subtype.val_injective.comp incl.injective)
  let intoD (Q : D') : D := ⟨Q.val, by
    obtain ⟨j, hj⟩ := Q.property
    rw [← hj]
    exact (incl j).property⟩
  let complete' (Q : D') : CompleteSpace Q.val := complete (intoD Q)
  let := complete'
  let factors' (Q : D') : Factors Q.val :=
    (enc.apply_symm_apply Q) ▸ (C (enc.symm Q) : Factors (enc (enc.symm Q)).val)
  have recover (j : J) : factors' (enc j) = C j := by
    have transport (a b : J) (h : a = b) :
        (congrArg enc h ▸ (C a : Factors (enc a).val) : Factors (enc b).val) = C b := by
      subst b
      rfl
    exact transport _ _ (enc.symm_apply_apply j)
  let χ' (Q : D') := χ (enc.symm Q)
  have hχ' (Q : D') (p : Tail) h :
      Character.distribution (μ p.1) ((factors' Q).ρ p.1) ((factors' Q).admissible p.1)
        (baseSpectralSphericalTest F r p.1 h) = χ' Q p h := by
    obtain ⟨j, rfl⟩ := enc.surjective Q
    rw [recover]
    exact (hχ j p h).trans (congrArg (fun j => χ j p h) (enc.symm_apply_apply j).symm)
  obtain ⟨R, P, hInj, hUnit, hLoc, hEx, hSat⟩ :=
    generalLinearFactoredLevelPresentations.{u, uV} F r hPD T i hi I e hc mInf ν s D' complete'
      factors' (fun Q hQ => hD Q (intoD ⟨Q, hQ⟩).property) χ' hχ'
  refine ⟨fun j => R (enc j), fun j => P (enc j), hInj.comp enc.injective,
    fun j => hUnit (enc j), ?_, fun j => hEx (enc j), ?_⟩
  · intro j p
    exact recover j ▸ hLoc (enc j) p
  · intro j p hp
    simpa only [χ', enc.symm_apply_apply] using hSat (enc j) p hp

end Presentations

section LocalCoordinates

open GlobalizationTensor

universe uJ

variable (p : Places)

private local instance : MeasurableSpace (FiniteLocalGL F n p) := borel _
private local instance : BorelSpace (FiniteLocalGL F n p) := ⟨rfl⟩
private local instance : (finiteIntegralHaar F n p).IsHaarMeasure := finiteIntegralHaar_isHaar F n p
private local instance : T2Space (FiniteLocalGL F n p) :=
  (FiniteAdelicGL.localGL_flathTopology p r).1
private local instance : LocallyCompactSpace (FiniteLocalGL F n p) :=
  (FiniteAdelicGL.localGL_flathTopology p r).2.1
private local instance : TotallyDisconnectedSpace (FiniteLocalGL F n p) :=
  (FiniteAdelicGL.localGL_flathTopology p r).2.2.1
private local instance : T2Space (Gp p) :=
  (localGLHomeomorph F n (.inr p)).symm.toHomeomorph.t2Space

variable {V : Type uJ} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (Gp p) V) (hρ : IsAdmissible ρ)
  (A : LocalRealization F n p) (hA : A.IsAdmissible)

set_option hygiene false in local notation "d" => localGLHomeomorph F n (.inr p)
set_option hygiene false in local notation "m" => finiteIntegralHaar F n p
set_option hygiene false in local notation "pull" => baseSpectralFiniteTest F n p

set_option maxHeartbeats 2300000 in
/-- In the normalized finite coordinates, a factor and the equivalent
arithmetic component have the same ordinary trace. -/
theorem baseSpectralOrdinaryLocalTrace
    (E : (localRealizationPlaceRepresentation A).Equiv ρ)
    (f : SchwartzBruhat (FiniteLocalGL F n p)) :
    Character.distribution (μ p) ρ hρ (pull f) =
      Character.distribution m A.representation hA f := by
  let coords : (Gp p) ≃ₜ* FiniteLocalGL F n p := d
  exact localFactor_distribution_eq coords m ρ hρ A.representation hA E f

set_option maxHeartbeats 1000000 in
/-- The unitary form of a finite cuspidal trace factor gives a unitary form
on the arithmetic component in the corresponding finite coordinates. -/
theorem baseSpectralLocalUnitarizable
    (E : (localRealizationPlaceRepresentation A).Equiv ρ) (h : IsUnitarizable ρ) :
    IsUnitarizable A.representation := by
  have h' := (isUnitarizable_iff_of_equiv E).2 h
  let coords : (Gp p) ≃ₜ* FiniteLocalGL F n p := d
  have h'' := h'.comp coords.symm.toMonoidHom
  have heq : (localRealizationPlaceRepresentation A).comp coords.symm.toMonoidHom = A.representation := by
    ext1 g
    change A.representation (coords (coords.symm g)) = A.representation g
    rw [coords.apply_symm_apply]
  exact heq ▸ h''

set_option maxHeartbeats 3400000 in
/-- The normalized trace in finite coordinates transports the determinant
intertwiner to the arithmetic component and preserves the weighted trace. -/
theorem baseSpectralWeightedLocalTrace
    (E : Nonempty ((localRealizationPlaceRepresentation A).Equiv ρ))
    (κ : (p.adicCompletion F)ˣ →* Circle) (B : V ≃ₗ[ℂ] V)
    (hB : B.toLinearMap ≠ 0)
    (hcov : ∀ g x, ρ g (B x) = (κ (GeneralLinear.determinant (d g)) : ℂ) • B (ρ g x)) :
    ∃ B' : Module.End ℂ A.Space, IsKappaIntertwiner κ A.representation B' ∧
      ∀ f : SchwartzBruhat (FiniteLocalGL F n p),
        twistedDistribution (μ p) ρ hρ B.toLinearMap (pull f) =
          twistedDistribution m A.representation hA B' f := by
  let coords : (Gp p) ≃ₜ* FiniteLocalGL F n p := d
  obtain ⟨B', hB', hcov', hTrace⟩ :=
    localFactorWeightedTraceCoordinates coords m ρ hρ A.representation hA E
      (κ.comp GeneralLinear.determinant) B.toLinearMap hB hcov
  exact ⟨B', ⟨hB', hcov'⟩, hTrace⟩

end LocalCoordinates

end Langlands.TraceFormula
