import Langlands.Automorphic.PresentedUnramifiedConstruction
import Langlands.TraceFormula.BaseSpectralSphericalCharacter
import Langlands.TraceFormula.CuspidalLocalSphericalTrace
import Langlands.TraceFormula.GeneralLinearCuspidalLocalComponentTraceStatement
import Langlands.TraceFormula.LocalFactorTraceCoordinates

/-! # Satake labels of the spherical traces of factored cuspidal summands -/

noncomputable section

open AlgebraicGeometry MeasureTheory
open Langlands.Automorphic Langlands.BaseChange Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Hecke Langlands.HarmonicAnalysis Langlands.Unramified
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

universe u uV w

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
private local instance {F : Type u} [Field F] [NumberField F] {n : ℕ} {p : FinitePlace F}
    (A : LocalRealization F n p) : AddCommGroup A.Space := Submodule.addCommGroup _
private local instance {R : Type u} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    MeasurableSpace (GeneralLinear n R) := borel _
private local instance {R : Type u} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    BorelSpace (GeneralLinear n R) := ⟨rfl⟩

variable {F : Type u} [Field F] [NumberField F] {r : ℕ}

section Local

variable (p : FinitePlace F)

set_option hygiene false in
local notation "n" => (r + 1)
set_option hygiene false in
local notation "G" => cyclicBaseGroup F n
set_option hygiene false in
local notation "Gp" => PlaceGroupPoints F G (.inr p)
set_option hygiene false in
local notation "M" => FiniteLocalGL F n p
set_option hygiene false in
local notation "d" => (show Gp ≃ₜ* M from localGLHomeomorph F n (.inr p))
set_option hygiene false in
local notation "μ" => finiteIntegralHaar F n p
set_option hygiene false in
local notation "ν" => baseSpectralFiniteHaar F n p
set_option hygiene false in
local notation "H" => SphericalHeckeAlgebra (CompletionPadic.padicField p) r

private local instance : IsAffine (G).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)
private local instance : Smooth (G).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)
private local instance : MeasurableSpace Gp := borel _
private local instance : BorelSpace Gp := ⟨rfl⟩
private local instance : T2Space M := (FiniteAdelicGL.localGL_flathTopology p r).1
private local instance : LocallyCompactSpace M := (FiniteAdelicGL.localGL_flathTopology p r).2.1
private local instance : TotallyDisconnectedSpace M := (FiniteAdelicGL.localGL_flathTopology p r).2.2.1
private local instance : T2Space Gp := (d).toHomeomorph.symm.t2Space
private local instance : LocallyCompactSpace Gp :=
  (d).toHomeomorph.locallyCompactSpace_iff.mpr (FiniteAdelicGL.localGL_flathTopology p r).2.1
private local instance : TotallyDisconnectedSpace Gp := (d).toHomeomorph.symm.totallyDisconnectedSpace
private local instance : (ν).IsHaarMeasure := baseSpectralFiniteHaar_isHaar F n p

variable (A : LocalRealization F n p) {V : Type w} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ Gp V) (hρ : IsAdmissible ρ)

/-- The normalized spherical traces of an admissible factor give the Satake character of
an equivalent irreducible admissible arithmetic local component. -/
def FactoredCuspidalLocalSatakeLabelStatement : Prop :=
  A.IsIrreducible → A.IsAdmissible →
  Nonempty ((localRealizationPlaceRepresentation A).Equiv ρ) →
  ∀ χ : H →ₐ[ℂ] ℂ,
    (∀ h : H, Character.distribution ν ρ hρ (baseSpectralSphericalTest F r p h) = χ h) →
    ∃ a : Eigenvalues n, A.HasSphericalHeckeSpectrum a ∧
      IsSatakeCharacter (CompletionPadic.padicField p) r a χ

set_option maxHeartbeats 6000000 in
theorem factoredCuspidalLocalSatakeLabel : FactoredCuspidalLocalSatakeLabelStatement p A ρ hρ := by
  intro hI hA ⟨e⟩ χ hχ
  have hTrace (h : H) :
      Character.distribution μ A.representation hA (finiteSphericalTest p r h) = χ h := by
    rw [← hχ h, baseSpectralSphericalTest_eq_baseSpectralFiniteTest]
    exact (localFactor_distribution_eq (d) μ ρ hρ A.representation hA e
      (finiteSphericalTest p r h)).symm
  have hOne := (hTrace 1).trans χ.map_one
  have hSph : A.SphericalVectors ≠ ⊥ := by
    intro hbot
    rw [finiteSphericalTest_one, distribution_characteristic_of_mass_one _ _ _ _ _
      (finiteIntegralHaar_self F n p), FiniteAdelicGL.localIntegral_eq_sphericalSubgroup F p r] at hOne
    change ((Module.finrank ℂ A.SphericalVectors : ℕ) : ℂ) = 1 at hOne
    rw [hbot, finrank_bot, Nat.cast_zero] at hOne
    exact zero_ne_one hOne
  obtain ⟨a, ha⟩ := A.exists_sphericalHeckeSpectrum hI hA hSph
  refine ⟨a, ha, cuspidalLocalSphericalTrace p r A a hI hA ha χ (fun h => ?_)⟩
  rw [hTrace, hOne, one_mul]

end Local

variable [CompactSpace (AdeleQuotient F)]

/-- Local spectra specified on a full cofinite set give a numerical system agreeing with
the spectral presentation at almost all places. -/
def FactoredCuspidalSatakeLabelsStatement : Prop :=
  ∀ {R : CuspidalOperatorRealization F r} (P : CuspidalSpectralPresentation.{u,uV} R)
    (S : Finset (FinitePlace F)),
    (∀ p, (P.localComponent p).IsIrreducible ∧ (P.localComponent p).IsAdmissible) →
    ∀ a : ∀ p ∉ S, Eigenvalues (r + 1),
      (∀ p hp, (P.localComponent p).HasSphericalHeckeSpectrum (a p hp)) →
      (SpectralSystem.mk S a).SameEulerPolynomials P.spectralSystem

set_option maxHeartbeats 2200000 in
theorem factoredCuspidalSatakeLabels : FactoredCuspidalSatakeLabelsStatement.{u,uV} (F := F) (r := r) := by
  intro R P S hP a ha
  exact Filter.Eventually.of_forall fun p hp hp' => congrArg Eigenvalues.eulerPolynomial
    ((P.localComponent p).eq_of_hasSphericalHeckeSpectrum (hP p).1 (hP p).2 (ha p hp) (P.hasSpectrum p hp'))

end Langlands.TraceFormula
