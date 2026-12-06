import Langlands.Automorphic.DeterminantMultipleSpectrum
import Langlands.BaseChange.TwistedCharacter.HeckeCornerRestriction
import Langlands.TraceFormula.BaseSpectralSphericalCharacter
import Langlands.TraceFormula.CharacterTwistedSphericalTraceRatio
import Langlands.TraceFormula.GeneralLinearDeterminantCuspidalTrace

/-! # Character-twisted traces on finite spherical tests of general linear groups -/

noncomputable section

open AlgebraicGeometry MeasureTheory NumberField
open Langlands.BaseChange Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.AdelicFunctoriality Langlands.GroupScheme Langlands.HarmonicAnalysis
open Langlands.Hecke Langlands.Unramified
open Langlands.TraceFormula.GlobalizationTensor Langlands.TraceFormula.L2Factorization
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

universe u v

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable (F : Type u) [Field F] [NumberField F] (r : ℕ) (p : Global.FinitePlace F)

local notation "G" => cyclicBaseGroup F (r + 1)
local notation "Gp" => PlaceGroupPoints F G (Sum.inr p)
local notation "U" => baseSpectralIntegralSubgroup F (r + 1) p
local notation "μ" => baseSpectralFiniteHaar F (r + 1) p
local notation "hU" => isCompact_baseSpectralIntegralSubgroup F r p
local notation "sph" => baseSpectralSphericalTest F r p
local notation "H" => SphericalHeckeAlgebra (CompletionPadic.padicField p) r

private local instance : IsAffine (G).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin (r + 1)) (CommRingCat.of F)
private local instance : Smooth (G).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin (r + 1)) (CommRingCat.of F)
private local instance : MeasurableSpace Gp := borel _
private local instance : BorelSpace Gp := ⟨rfl⟩
private local instance : LocallyCompactSpace Gp := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  exact (localMatrixHomeomorph F (r + 1) p).toHomeomorph.locallyCompactSpace_iff.mpr
    (LocalFieldTopology.generalLinear_locallyCompactSpace (FiniteCompletion F p) (r + 1))
private local instance : T2Space Gp := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  let := LocalFieldTopology.generalLinear_t2Space (FiniteCompletion F p) (r + 1)
  exact (localMatrixHomeomorph F (r + 1) p).symm.t2Space
private local instance : TotallyDisconnectedSpace Gp := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (FiniteCompletion F p) (r + 1)
  exact (localMatrixHomeomorph F (r + 1) p).toHomeomorph.symm.totallyDisconnectedSpace
private local instance : (μ).IsHaarMeasure := baseSpectralFiniteHaar_isHaar F (r + 1) p

/-- The determinant weight of an unramified Hecke character is trivial on the integral
subgroup of the finite scheme points. -/
theorem adelicUnitaryDeterminant_ofPlace_eq_one_of_isUnramifiedAt
    (χ : HeckeCharacter F) (hχ : χ.HasFiniteOrder) (hp : χ.IsUnramifiedAt p)
    (g : Gp) (hg : g ∈ U) :
    (adelicUnitaryDeterminant F (r + 1) χ hχ (ofPlace F G (.inr p) g) : ℂ) = 1 := by
  refine (adelicUnitaryDeterminant_ofPlace F (r + 1) χ hχ p g).trans ?_
  exact congrArg Units.val (χ.finiteLocalDeterminant_eq_one_of_isUnramifiedAt (r + 1)
    p hp (localGLHomeomorph F (r + 1) (.inr p) g) hg)

variable {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- With a nonzero integral fixed space, the twisted trace of a spherical test equals
the twisted trace of the spherical unit times the ordinary spherical character of the test.
With zero fixed space, every twisted spherical trace vanishes. -/
def BaseSpectralCharacterTwistedTraceStatement (ρ : Representation ℂ Gp V)
    (hρ : IsAdmissible ρ) (A : Module.End ℂ V) : Prop :=
  ρ.IsIrreducible → Langlands.IsUnitarizable (V := V) ρ →
  ∀ ω : Gp → ℂ,
    (∀ (g : Gp) (x : V), ρ g (A x) = ω g • A (ρ g x)) → (∀ g ∈ U, ω g = 1) →
  ((fixedVectors ρ (U).toSubgroup ≠ ⊥) →
    ∃ χ : H →ₐ[ℂ] ℂ,
      (∀ h : H, Character.distribution μ ρ hρ (sph h) = χ h) ∧
      (∀ h : H, ‖χ h‖ ≤ ∫ x, ‖h x‖ ∂(sphericalHaar (CompletionPadic.padicField p) r)) ∧
      (∀ h : H, χ (star h) = starRingEnd ℂ (χ h)) ∧
      (∀ h : H, twistedDistribution μ ρ hρ A (sph h) =
        twistedDistribution μ ρ hρ A (sph 1) * χ h)) ∧
  ((fixedVectors ρ (U).toSubgroup = ⊥) → ∀ h : H, twistedDistribution μ ρ hρ A (sph h) = 0)

theorem baseSpectralCharacterTwistedTrace (ρ : Representation ℂ Gp V) (hρ : IsAdmissible ρ)
    (A : Module.End ℂ V) :
    BaseSpectralCharacterTwistedTraceStatement F r p ρ hρ A := by
  intro hirr hu ω hA hω
  constructor
  · intro hfix
    obtain ⟨χ, hdist, hbound, hstar⟩ := baseSpectralSphericalCharacter F r p ρ hρ hirr hu hfix
    have hline := finrank_fixedVectors_eq_one_of_corner_comm μ ρ hρ.1 U hU
      (baseSpectralSphericalCorner_mul_comm F r p) hirr (hρ.2 U) hfix
    refine ⟨χ, hdist, hbound, hstar, fun h => ?_⟩
    let e := baseSpectralSphericalCorner F r p h
    have hχ : χ h = cornerCharacter μ hρ.1 U hU hline e := by
      rw [← hdist h]
      exact Character.distribution_eq_fixedVectors μ ρ hρ U e.property
    have hratio := characterTwistedSphericalTraceRatio μ U hU ρ hρ ω A hA hω hline e
    rw [← hχ, mul_comm] at hratio
    simpa only [baseSpectralSphericalTest, map_one] using hratio
  · intro hfix h
    let e := baseSpectralSphericalCorner F r p h
    exact twistedDistribution_eq_zero_on_biInvariant_of_fixedVectors_eq_bot μ U ρ hρ hfix A
      ⟨_, e.property⟩

end Langlands.TraceFormula
