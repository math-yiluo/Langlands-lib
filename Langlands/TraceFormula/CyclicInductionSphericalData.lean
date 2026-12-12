import Langlands.TraceFormula.CyclicInductionFactoredSpectralLevel
import Langlands.TraceFormula.FactoredCuspidalSatakeLabels
import Langlands.TraceFormula.GeneralLinearFactoredCuspidalPresentations
import Langlands.TraceFormula.WeilGeneralLinearCuspidalTransport

/-! # Arithmetic presentations for spherical trace expansions -/

noncomputable section

universe u w

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Automorphic Langlands.Automorphic.GroupSchemeFunctions
open Langlands.BaseChange Langlands.HarmonicAnalysis
open Langlands.Global hiding InfinitePlace
open Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme Langlands.Hecke Langlands.Unramified

namespace Langlands.TraceFormula

open CyclicInductionFactored WeilGeneralLinearCuspidalTransport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000

attribute [local instance] factoredSpectralAffine factoredSpectralSmooth factoredSpectralMeasurable
  factoredSpectralBorel factoredSpectralLocallyCompact factoredSpectralTotallyDisconnected
  factoredSpectralHaar

private local instance (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
private local instance (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
private local instance (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
private local instance (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
private local instance {F : Type u} [Field F] [NumberField F] {n : ℕ} {p : FinitePlace F}
    (A : LocalRealization F n p) : AddCommGroup A.Space := Submodule.addCommGroup _

variable (F : Type u) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] (r : ℕ)

set_option hygiene false in local notation "n" => (r + 1)
set_option hygiene false in local notation "G" => cyclicBaseGroup F n
set_option hygiene false in local notation "Z" => Gm (Spec (CommRingCat.of F))
set_option hygiene false in local notation "z" =>
  GroupScheme.GeneralLinear.scalarTorus (Fin n) (CommRingCat.of F)
set_option hygiene false in local notation "hi" => scalarCharacter_injective F r
set_option hygiene false in local notation "zIso" => splitTorus.gmIso (Spec (CommRingCat.of F))
set_option hygiene false in local notation "hc" => scalar_isCentral F r
set_option hygiene false in local notation "hG" => isConnectedReductive_generalLinear F (Fin n)
set_option hygiene false in local notation "U" => baseSpectralIntegralSubgroup F n
set_option hygiene false in local notation "μ" => baseSpectralFiniteHaar F n

private local instance : (characterRestrict z).range.FiniteIndex := scalarCharacter_finiteIndex F r
private local instance : (Measure.haar : Measure (normOneSubgroup F G)).IsMulRightInvariant :=
  normOneHaarRightInvariant F G (hG).smooth (hG).connectedSpace

set_option hygiene false in local notation "S" =>
  fullAEL2CuspidalSubmodule F G parabolicDynamic hG Z z hi PUnit zIso hc
set_option hygiene false in local notation "π" =>
  fullAEL2CuspidalBoundedRightAction F G parabolicDynamic hG Z z hi PUnit zIso hc

variable (mInf : Measure (InfiniteAdelicGroupPoints F G))
  (ν : Measure (AdelicGroupPoints F G)) (s : Finset (FinitePlace F))

set_option hygiene false in local notation "Factors" Q =>
  RestrictedCuspidalTraceFactors F G parabolicDynamic hG Z z hi PUnit zIso hc U μ mInf ν Q
set_option hygiene false in local notation "Tail" => {p : FinitePlace F // p ∉ s}
set_option hygiene false in local notation "H[" p "]" =>
  SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r
set_option hygiene false in local notation "Spherical[" C "]" =>
  {Q // ∀ p : Tail, fixedVectors ((C Q).ρ p.1) (U p.1).toSubgroup ≠ ⊥}
set_option hygiene false in local notation "Tr[" C "," p "]" =>
  Character.distribution (μ p) ((C).ρ p) ((C).admissible p)
set_option hygiene false in local notation "sph[" p "]" => baseSpectralSphericalTest F r p.1

set_option maxHeartbeats 4200000 in
/-- Arithmetic presentations for factored cuspidal summands, with local Satake labels
where the ordinary traces are given by spherical Hecke characters. -/
def HasCuspidalSphericalPresentations {I : Type u} (q : I → Submodule ℂ S)
    [∀ Q, CompleteSpace (q Q)] (C : ∀ Q, Factors (q Q))
    (χ : Spherical[C] → (p : Tail) → H[p] →ₐ[ℂ] ℂ) : Prop :=
  ∃ (R : I → CuspidalOperatorRealization F r)
    (P : ∀ Q, CuspidalSpectralPresentation.{u,w} (R Q))
    (a : Spherical[C] → Tail → Eigenvalues n),
    Function.Injective (fun Q => (R Q).isoClass) ∧
    (∀ (Q : I) (p : FinitePlace F),
      ((P Q).localComponent p).IsIrreducible ∧ ((P Q).localComponent p).IsAdmissible ∧
      Nonempty ((localRealizationPlaceRepresentation ((P Q).localComponent p)).Equiv ((C Q).ρ p))) ∧
    (∀ (Q : Spherical[C]) (p : Tail), ((P Q.1).localComponent p.1).HasSphericalHeckeSpectrum (a Q p)) ∧
    (∀ (Q : Spherical[C]) (p : Tail),
      IsSatakeCharacter (CompletionPadic.padicField p.1) r (a Q p) (χ Q p)) ∧
    ∀ Q : Spherical[C],
      (SpectralSystem.mk s fun p hp => a Q ⟨p, hp⟩).SameEulerPolynomials (P Q.1).spectralSystem

set_option maxHeartbeats 4200000 in
/-- On each arithmetic presentation, the labels determined by the spherical trace
characters agree cofinitely in Euler polynomials with the presented spectrum. -/
def CuspidalSphericalPresentationsStatement : Prop :=
  ∀ (D : Set (Submodule ℂ S)) (complete : ∀ Q : D, CompleteSpace Q.val), letI := complete
    ∀ (C : ∀ Q : D, Factors Q.val),
    (∀ Q ∈ D, IsIrreducibleClosedSummand π Q) →
    ∀ (χ : Spherical[C] → (p : Tail) → H[p] →ₐ[ℂ] ℂ),
    (∀ (Q : Spherical[C]) (p : Tail) (h : H[p]), Tr[C Q.1, p.1] (sph[p] h) = χ Q p h) →
    HasCuspidalSphericalPresentations.{u,w} F r mInf ν s (fun Q : D => Q.val) C χ

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 650000 in
theorem cuspidalSphericalPresentations :
    CuspidalSphericalPresentationsStatement.{u,w} F r mInf ν s := by
  classical
  intro D complete C hD χ hOrd
  let := complete
  have h := generalLinearFactoredCuspidalPresentations.{u,w} F r parabolicDynamic
    Z z hi PUnit zIso hc U μ mInf ν D complete C hD
  obtain ⟨R, P, _, hInj, _, _, hLoc⟩ := h
  have hA (Q : Spherical[C]) (p : Tail) :=
    factoredCuspidalLocalSatakeLabel p.1 ((P Q.1).localComponent p.1) ((C Q.1).ρ p.1)
      ((C Q.1).admissible p.1) (hLoc Q.1 p.1).1 (hLoc Q.1 p.1).2.1 (hLoc Q.1 p.1).2.2
      (χ Q p) (hOrd Q p)
  choose a ha hSatake using hA
  exact ⟨R, P, a, hInj, hLoc, ha, hSatake, fun Q =>
    factoredCuspidalSatakeLabels (P Q.1) s (fun p => ⟨(hLoc Q.1 p).1, (hLoc Q.1 p).2.1⟩)
      (fun p hp => a Q ⟨p, hp⟩) (fun p hp => ha Q ⟨p, hp⟩)⟩

variable [ν.IsHaarMeasure]

set_option maxHeartbeats 4200000 in
/-- Ordinary spherical expansion at a fixed level for the scalar split centre,
together with its arithmetic presentations and Satake labels. -/
def SplitCentreCuspidalSphericalDataStatement
    (F : Type u) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] (r : ℕ)
    (mInf : Measure (InfiniteAdelicGroupPoints F G)) (ν : Measure (AdelicGroupPoints F G))
    (s : Finset (FinitePlace F)) [ν.IsHaarMeasure] : Prop :=
  mInf.IsHaarMeasure →
  ∃ (D : Set (Submodule ℂ S)) (complete : ∀ Q : D, CompleteSpace Q.val), letI := complete
    ∃ (C : ∀ Q : D, Factors Q.val) (χ : Spherical[C] → (p : Tail) → H[p] →ₐ[ℂ] ℂ),
    (∀ Q ∈ D, IsIrreducibleClosedSummand π Q) ∧
    IsHilbertSum ℂ (fun Q : D => Q.val) (fun Q : D => Q.val.subtypeₗᵢ) ∧
    (∀ (Q : Spherical[C]) (p : Tail) (h : H[p]), Tr[C Q.1, p.1] (sph[p] h) = χ Q p h) ∧
    (∀ (Q : Spherical[C]) (p : Tail) (h : H[p]),
      ‖χ Q p h‖ ≤ ∫ x, ‖h x‖ ∂(sphericalHaar (CompletionPadic.padicField p.1) r)) ∧
    (∀ (Q : Spherical[C]) (p : Tail) (h : H[p]), χ Q p (star h) = starRingEnd ℂ (χ Q p h)) ∧
    CuspidalSphericalExpansionSums F r parabolicDynamic Z z hi PUnit zIso hc mInf ν s D C χ ∧
    HasCuspidalSphericalPresentations.{u,w} F r mInf ν s (fun Q : D => Q.val) C χ

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 650000 in
theorem splitCentreCuspidalSphericalData :
    SplitCentreCuspidalSphericalDataStatement.{u,w} F r mInf ν s := by
  intro hInf
  have h := generalLinearCuspidalSphericalExpansion F r parabolicDynamic
    Z z hi PUnit zIso hc mInf ν s hInf
  obtain ⟨D, complete, C, χ, hD, hSum, hOrd, hBound, hStar, hExpand⟩ := h
  let := complete
  exact ⟨D, complete, C, χ, hD, hSum, hOrd, hBound, hStar, hExpand,
    cuspidalSphericalPresentations F r mInf ν s D complete C hD χ hOrd⟩

variable (detChar : HeckeCharacter F) (hdetChar : detChar.HasFiniteOrder)

set_option hygiene false in local notation "ω" =>
  (adelicUnitaryDeterminant F n detChar hdetChar).toMonoidHom
set_option hygiene false in local notation "Spectra" =>
  GeneralLinearCharacterCuspidalSpectra F n parabolicDynamic Z z hi PUnit zIso hc ω
    (adelicUnitaryDeterminant_trivial_positiveRational F n detChar hdetChar Z z PUnit zIso)
    (adelicUnitaryDeterminant F n detChar hdetChar).continuous
    (adelicUnitaryDeterminant_trivial_radical F n detChar hdetChar parabolicDynamic)
set_option hygiene false in local notation "Fixed[" D "]" => {Q : (D).summands // (D).perm Q = Q}

set_option maxHeartbeats 5200000 in
/-- Determinant-twisted spherical expansion at a fixed level for the scalar split centre.
The arithmetic presentations and Satake labels belong to the summands fixed by the
determinant multiplier. -/
def SplitCentreDeterminantSphericalDataStatement : Prop :=
  have := ‹ν.IsHaarMeasure›;
  mInf.IsHaarMeasure →
  detChar.HasPrescribedInfinityComponent 1 →
  (∀ p ∉ s, detChar.IsUnramifiedAt p) →
  ∃ D : Spectra, letI := D.complete
    ∃ (C : ∀ Q : Fixed[D], Factors Q.val.val) (bad : Fixed[D] → Finset (FinitePlace F))
    (A : ∀ Q p, (C Q).V p ≃ₗ[ℂ] (C Q).V p) (c : Fixed[D] → ℂ)
    (χ : Spherical[C] → (p : Tail) → H[p] →ₐ[ℂ] ℂ),
    (∀ Q, (C Q).exceptional ⊆ bad Q ∧ c Q ≠ 0) ∧
    (∀ Q p g x,
      (C Q).ρ p g (A Q p x) = (ω (ofPlace F G (.inr p) g) : ℂ) • A Q p ((C Q).ρ p g x)) ∧
    (∀ Q p, p ∉ bad Q → ∀ x ∈ fixedVectors ((C Q).ρ p) (U p).toSubgroup, A Q p x = x) ∧
    (∀ (Q : Spherical[C]) (p : Tail) (h : H[p]), Tr[C Q.1, p.1] (sph[p] h) = χ Q p h) ∧
    (∀ (Q : Spherical[C]) (p : Tail) (h : H[p]),
      ‖χ Q p h‖ ≤ ∫ x, ‖h x‖ ∂(sphericalHaar (CompletionPadic.padicField p.1) r)) ∧
    (∀ (Q : Spherical[C]) (p : Tail) (h : H[p]), χ Q p (star h) = starRingEnd ℂ (χ Q p h)) ∧
    DeterminantSphericalExpansionSums F r parabolicDynamic Z z hi PUnit zIso hc mInf ν s
      detChar hdetChar D C bad A c χ ∧
    HasCuspidalSphericalPresentations.{u,w} F r mInf ν s (fun Q : Fixed[D] => Q.val.val) C χ

set_option maxHeartbeats 11000000 in
set_option synthInstance.maxHeartbeats 650000 in
theorem splitCentreDeterminantSphericalData :
    SplitCentreDeterminantSphericalDataStatement.{u,w} F r mInf ν s detChar hdetChar := by
  classical
  intro hHaar hInf hUnram
  have h := generalLinearDeterminantSphericalExpansion F r detChar hdetChar parabolicDynamic
    Z z hi PUnit zIso hc mInf ν s hHaar hInf hUnram
  obtain ⟨D, C, bad, A, c, χ, hbad, hcov, hfix, hOrd, hBound, hStar, hExpand⟩ := h
  let := D.complete
  let D' : Set (Submodule ℂ S) := {Q | ∃ h : Q ∈ D.summands, D.perm ⟨Q, h⟩ = ⟨Q, h⟩}
  let toFixed (Q : D') : Fixed[D] := ⟨⟨Q.val, Q.property.choose⟩, Q.property.choose_spec⟩
  let ofFixed (Q : Fixed[D]) : D' := ⟨Q.val.val, ⟨Q.val.property, Q.property⟩⟩
  let complete (Q : D') : CompleteSpace Q.val := D.complete (toFixed Q).val
  let := complete
  let C' (Q : D') : Factors Q.val := C (toFixed Q)
  let χ' (Q : Spherical[C']) (p : Tail) : H[p] →ₐ[ℂ] ℂ := χ ⟨toFixed Q.1, Q.2⟩ p
  have hD (Q : Submodule ℂ S) (hQ : Q ∈ D') : IsIrreducibleClosedSummand π Q :=
    D.irreducible Q hQ.choose
  have hData := cuspidalSphericalPresentations.{u,w} F r mInf ν s D' complete C' hD χ'
    (fun Q p => hOrd ⟨toFixed Q.1, Q.2⟩ p)
  obtain ⟨R, P, a, hInj, hLoc, ha, hSatake, hEuler⟩ := hData
  let sphericalOfFixed (Q : Spherical[C]) : Spherical[C'] := ⟨ofFixed Q.1, Q.2⟩
  refine ⟨D, C, bad, A, c, χ, hbad, hcov, hfix, hOrd, hBound, hStar, hExpand,
    ⟨fun Q => R (ofFixed Q), fun Q => P (ofFixed Q), fun Q => a (sphericalOfFixed Q),
      ?_, fun Q => hLoc (ofFixed Q), fun Q => ha (sphericalOfFixed Q),
      fun Q => hSatake (sphericalOfFixed Q), fun Q => hEuler (sphericalOfFixed Q)⟩⟩
  intro Q Q' hEq
  have hOf : ofFixed Q = ofFixed Q' := hInj hEq
  have hVal : Q.val.val = Q'.val.val := congrArg (fun P : D' => P.val) hOf
  exact Subtype.ext (Subtype.ext hVal)

end Langlands.TraceFormula
