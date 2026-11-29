import Langlands.BaseChange.PositiveRegularConcordance
import Langlands.BaseChange.ConcordanceRingEquiv
import Langlands.BaseChange.ExactNormCentralizer
import Langlands.TraceFormula.GeneralLinearBaseChangeLocal
import Langlands.Representation.Unramified.HeckeOperators

/-! # Calibration in the supplied local field models -/

noncomputable section

universe u v w

open MeasureTheory
open scoped ComplexOrder

namespace Langlands.TraceFormula

open Langlands.BaseChange Langlands.Global Langlands.HarmonicAnalysis
open Langlands.JacquetLanglands Langlands.Unramified

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

private local instance {R : Type u} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    MeasurableSpace (GeneralLinear n R) := borel _
private local instance {R : Type u} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    BorelSpace (GeneralLinear n R) := ⟨rfl⟩

variable (K L : Type u) [Field K] [Field L] [NumberField K] [Algebra K L]
  [FiniteDimensional K L] (v₀ : FinitePlace K)

local notation "A" => FiniteCompletion K v₀
local notation "B" => LocalBaseChangeAlgebra K L (Sum.inr v₀)

private local instance : Algebra A B := LocalBaseChangeAlgebra.algebra K L (.inr v₀)

/-- Under the coefficient identifications at the distinguished finite place,
the spherical measures pull back to Haar measures on the actual local groups.
Concordance pulls back with them. A regular elliptic norm pair admits a
calibration pair for these spherical measures with a nonnegative ordinary
test of value one at the ordinary norm. -/
def DistinguishedLocalCalibrationStatement : Prop :=
  ∀ (globalTwist : L ≃ₐ[K] L) (p : ℕ) [Fact p.Prime]
    (F : PadicField.{v} p) (E : PadicField.{w} p)
    [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
    (σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier) (degree r : ℕ),
    IsCyclicAlgebra σ degree →
    ∀ (eF : A ≃+* F.Carrier) (eE : B ≃+* E.Carrier)
      (hF : Continuous eF) (hF' : Continuous eF.symm)
      (hE : Continuous eE) (hE' : Continuous eE.symm),
      (∀ a : A, eE (algebraMap A B a) = algebraMap F.Carrier E.Carrier (eF a)) →
      (∀ a : B, eE (localGalois K L globalTwist (.inr v₀) a) = σ (eE a)) →
      let κF := generalLinearRingEquiv (n := r + 1) eF hF hF'
      let κE := generalLinearRingEquiv (n := r + 1) eE hE hE'
      let μF := sphericalHaar F r
      let μE := sphericalHaar E r
      let μA := μF.map κF.symm
      let μB := μE.map κE.symm
      μA.IsHaarMeasure ∧ μB.IsHaarMeasure ∧
      (∀ (φ : GeneralLinear (r + 1) E.Carrier → ℂ)
          (f : GeneralLinear (r + 1) F.Carrier → ℂ),
          AreConcordant σ degree μF μE φ f →
          AreConcordant (F := A) (localGalois K L globalTwist (.inr v₀)) degree
            μA μB (φ ∘ κE) (f ∘ κF)) ∧
      ∀ (δ : GeneralLinear (r + 1) B) (γ : GeneralLinear (r + 1) A),
        IsNormAssociated (localGalois K L globalTwist (.inr v₀)) degree δ γ → IsRegularElliptic γ →
        ∃ (φ : SchwartzBruhat (GeneralLinear (r + 1) E.Carrier))
          (f : SchwartzBruhat (GeneralLinear (r + 1) F.Carrier)),
          AreConcordant σ degree μF μE φ f ∧
          ConcordAt σ degree μF μE φ f (κE δ) (κF γ) ∧
          f (κF γ) = 1 ∧ (∀ x, 0 ≤ f x)

theorem distinguishedLocalCalibration :
    DistinguishedLocalCalibrationStatement.{u, v, w} K L v₀ := by
  intro globalTwist p _ F E _ _ σ degree r hCyclic eF eE hF hF' hE hE' hScalar hTwist
    κF κE μF μE μA μB
  let : Module.Finite F.Carrier E.Carrier := hCyclic.1
  let : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  let : IsModuleTopology F.Carrier E.Carrier := isModuleTopology_padic_extension F E
  let : IsModuleTopology A B := LocalBaseChangeAlgebra.isModuleTopology K L (.inr v₀)
  have hAlgebraA : Continuous (algebraMap A B) :=
    IsModuleTopology.continuous_of_linearMap (Algebra.linearMap A B)
  have hAlgebraF : Continuous (algebraMap F.Carrier E.Carrier) :=
    IsModuleTopology.continuous_of_linearMap (Algebra.linearMap F.Carrier E.Carrier)
  have hMapF : μA.map κF = μF := MeasurableEquiv.map_map_symm κF.toHomeomorph.toMeasurableEquiv
  have hMapE : μB.map κE = μE := MeasurableEquiv.map_map_symm κE.toHomeomorph.toMeasurableEquiv
  refine ⟨κF.symm.isHaarMeasure_map μF, κE.symm.isHaarMeasure_map μE, ?_, ?_⟩
  · intro φ f hMatch
    have hMatch' : AreConcordant σ degree (μA.map κF) (μB.map κE) φ f := by
      rwa [hMapF, hMapE]
    exact areConcordant_pullback_ringEquiv (F := A) (E := B)
      (σ := localGalois K L globalTwist (.inr v₀))
      eF eE hF hF' hE hE' hScalar hTwist hAlgebraA hAlgebraF μA μB φ f hMatch'
  · intro δ γ hAssoc hEll
    have hAssoc' : IsNormAssociated σ degree (κE δ) (κF γ) :=
      (generalLinearRingEquiv_isNormAssociated_iff eF eE hF hF' hE hE' hScalar hTwist δ γ).mpr hAssoc
    have hEll' : IsRegularElliptic (κF γ) :=
      (generalLinearRingEquiv_isRegularElliptic_iff eF hF hF' γ).mpr hEll
    obtain ⟨φ, f, _, _, _, hValue, hSign, hMatch, _⟩ :=
      positiveRegularConcordance F.Carrier E.Carrier σ degree (r + 1)
        hCyclic μF μE (κF γ) hEll'.1 ⟨_, hAssoc'⟩ Set.univ Filter.univ_mem
    exact ⟨φ, f, hMatch, hMatch.2 _ _ hAssoc' hEll'.1, hValue, hSign⟩

end Langlands.TraceFormula
