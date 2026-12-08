import Langlands.TraceFormula.GeneralLinearFactoredCuspidalPresentations
import Langlands.TraceFormula.FactoredCuspidalSatakeLabels
import Langlands.TraceFormula.GeneralLinearCuspidalSphericalExpansion
import Langlands.TraceFormula.GlobalizationLocalIdentification
import Langlands.TraceFormula.CuspidalCyclicStableWeakLiftReduction

/-! # Presentations with the level of a spherical trace expansion -/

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

variable (F : Type u) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] (r : ℕ)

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

variable (hPD : ParabolicDynamicStatement.{u})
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

set_option maxHeartbeats 3200000 in
/-- An irreducible family of factored cuspidal summands with normalized
spherical traces off `s` has arithmetic presentations at exactly this level.
Their components give the same local factors and their Satake characters
are the characters of the spherical traces. -/
def GeneralLinearFactoredLevelPresentationsStatement : Prop :=
  ∀ (D : Set (Submodule ℂ S)) (complete : ∀ Q : D, CompleteSpace Q.val), letI := complete
    ∀ (C : ∀ Q : D, Factors Q.val),
    (∀ Q ∈ D, IsIrreducibleClosedSummand π Q) →
    ∀ (χ : D → (p : Tail) → SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r →ₐ[ℂ] ℂ),
    (∀ (Q : D) (p : Tail) h,
      Character.distribution (μ p.1) ((C Q).ρ p.1) ((C Q).admissible p.1)
        (baseSpectralSphericalTest F r p.1 h) = χ Q p h) →
    ∃ (R : D → CuspidalOperatorRealization F r)
      (P : ∀ Q : D, CuspidalSpectralPresentation.{u, uV} (R Q)),
      Function.Injective (fun Q => (R Q).isoClass) ∧
      (∀ Q, HasUnitaryCentralCharacter (R Q)) ∧
      (∀ Q p, ((P Q).localComponent p).IsIrreducible ∧ ((P Q).localComponent p).IsAdmissible ∧
        Nonempty ((localRealizationPlaceRepresentation ((P Q).localComponent p)).Equiv ((C Q).ρ p))) ∧
      (∀ Q, (P Q).spectralSystem.exceptional = s) ∧
      ∀ (Q : D) (p : Tail) (hp : p.1 ∉ (P Q).spectralSystem.exceptional),
        IsSatakeCharacter (CompletionPadic.padicField p.1) r ((P Q).spectralSystem.eigenvalues p.1 hp) (χ Q p)

set_option maxHeartbeats 8500000 in
theorem generalLinearFactoredLevelPresentations :
    GeneralLinearFactoredLevelPresentationsStatement.{u, uV} F r hPD T i hi I e hc mInf ν s := by
  intro D complete C hD χ hχ
  obtain ⟨R, P₀, Φ, hInj, hΦ, _, hP₀⟩ :=
    generalLinearFactoredCuspidalPresentations.{u, uV} F r hPD T i hi I e hc U μ mInf ν D complete C hD
  have hLocal (Q : D) (p : Tail) :=
    factoredCuspidalLocalSatakeLabel p.1 ((P₀ Q).localComponent p.1) ((C Q).ρ p.1)
      ((C Q).admissible p.1) (hP₀ Q p.1).1 (hP₀ Q p.1).2.1 (hP₀ Q p.1).2.2 (χ Q p) (hχ Q p)
  choose a ha hSatake using hLocal
  choose P hEx hLabel hEq using fun Q : D =>
    StableWeakLiftGluing.exists_presentation_exceptional_eq (P₀ Q) s
      (fun p hp => a Q ⟨p, hp⟩) (fun p hp => ha Q ⟨p, hp⟩)
      (fun p => ⟨(hP₀ Q p).1, (hP₀ Q p).2.1⟩)
  refine ⟨R, P, hInj, fun Q => GlobalizationIdentification.hasUnitaryCentralCharacter_of_formClass
    F r hPD T i hi I e hc (R Q) (Φ Q) (hΦ Q), ?_, hEx, ?_⟩
  · intro Q p
    obtain ⟨a₀⟩ := hEq Q p
    obtain ⟨a₁⟩ := (hP₀ Q p).2.2
    have a₂ : (localRealizationPlaceRepresentation ((P Q).localComponent p)).Equiv
        (localRealizationPlaceRepresentation ((P₀ Q).localComponent p)) :=
      { toLinearEquiv := a₀.symm.toLinearEquiv
        isIntertwining' := fun g => a₀.symm.isIntertwining' (localGLHomeomorph F n (.inr p) g) }
    exact ⟨(isIrreducible_iff_of_equiv a₀).mp (hP₀ Q p).1,
      (isAdmissible_iff_of_equiv a₀).mp (hP₀ Q p).2.1, ⟨a₂.trans a₁⟩⟩
  · intro Q p hp
    rw [hLabel Q p.1 hp p.2]
    exact hSatake Q p

end Langlands.TraceFormula
