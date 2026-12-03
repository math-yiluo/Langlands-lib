import Langlands.TraceFormula.CuspidalLocalSphericalCharacter
import Langlands.TraceFormula.CyclicScalarSphericalInsertion

/-! # Spherical trace ratios of an actual lower local component -/

noncomputable section

universe u

open MeasureTheory
open Langlands.Automorphic Langlands.BaseChange Langlands.Correspondence Langlands.Global
open Langlands.HarmonicAnalysis Langlands.Hecke Langlands.Unramified
open scoped NumberField

namespace Langlands.TraceFormula

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 4500000

private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    MeasurableSpace (GeneralLinear n R) := borel _
private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    BorelSpace (GeneralLinear n R) := ⟨rfl⟩

variable {K : Type u} [Field K] [NumberField K]
  (v : Langlands.Global.FinitePlace K) (r : ℕ)

section Unit

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

/-- The lower spherical Hecke unit is the indicator of the integral subgroup. -/
theorem finiteSphericalTest_one : finiteSphericalTest v r 1 = TestFunction.characteristic
    (FiniteAdelicGL.localIntegral K (r + 1) v).isClopen
    (FiniteAdelicGL.isCompact_localIntegral K (r + 1) v) := by
  have hUnit : ∀ x : FiniteLocalGL K (r + 1) v, finiteSphericalTest v r 1 x =
      Set.indicator (FiniteAdelicGL.localIntegral K (r + 1) v : Set (FiniteLocalGL K (r + 1) v)) 1 x := by
    let F := CompletionPadic.padicField v
    let : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
    let := heckeFieldValuativeRel F
    let := heckeFieldLocalField F
    have hJ : (FiniteAdelicGL.localIntegral K (r + 1) v : Set (FiniteLocalGL K (r + 1) v)) =
        (sphericalOpenSubgroup F r : Set (GeneralLinear (r + 1) F.Carrier)) :=
      congrArg (fun H : Subgroup (FiniteLocalGL K (r + 1) v) => (H : Set (FiniteLocalGL K (r + 1) v)))
        (FiniteAdelicGL.localIntegral_eq_sphericalSubgroup K v r)
    have he : ⇑(1 : SphericalHeckeAlgebra F r) =
        Set.indicator (FiniteAdelicGL.localIntegral K (r + 1) v : Set (FiniteLocalGL K (r + 1) v)) 1 := by
      funext x
      rw [hJ, ← standardHeckeElement_zero F r, standardHeckeElement_apply,
        standardDiagonal_zero, TestFunction.doubleCosetSet_one]
      rfl
    intro x
    exact congrFun he x
  apply Langlands.Hecke.TestFunction.ext
  intro x
  exact (hUnit x).trans (Langlands.Hecke.TestFunction.characteristic_apply _ _ x).symm

end Unit

private local instance : T2Space (FiniteLocalGL K (r + 1) v) :=
  (FiniteAdelicGL.localGL_flathTopology v r).1
private local instance : LocallyCompactSpace (FiniteLocalGL K (r + 1) v) :=
  (FiniteAdelicGL.localGL_flathTopology v r).2.1
private local instance : TotallyDisconnectedSpace (FiniteLocalGL K (r + 1) v) :=
  (FiniteAdelicGL.localGL_flathTopology v r).2.2.1
private local instance : AddCommGroup (RationalInvariantFunctions K (r + 1)) := Submodule.addCommGroup _
private local instance : AddCommGroup (ContinuousRationalFunctions K (r + 1)) := Submodule.addCommGroup _
private local instance : AddCommGroup (FiniteSmoothRationalFunctions K (r + 1)) := Submodule.addCommGroup _
private local instance : AddCommGroup (AutomorphicForms K (r + 1)) := Submodule.addCommGroup _
private local instance (R : LocalRealization K (r + 1) v) : AddCommGroup R.Space :=
  Submodule.addCommGroup _

variable (R : LocalRealization K (r + 1) v) (a : Eigenvalues (r + 1))

local notation "μ" => finiteIntegralHaar K (r + 1) v
local notation "J" => FiniteAdelicGL.localIntegral K (r + 1) v
local notation "π" => R.representation

/-- A spherical spectrum in the actual realization gives a nonzero trace of the unit. -/
theorem localSpherical_unitTrace_ne_zero (hA : R.IsAdmissible) (ha : R.HasSphericalHeckeSpectrum a) :
    Character.distribution μ π hA (finiteSphericalTest v r 1) ≠ 0 := by
  have hfix : fixedVectors π (J).toSubgroup ≠ ⊥ := by
    rw [FiniteAdelicGL.localIntegral_eq_sphericalSubgroup K v r]
    exact ha.1
  let : Nontrivial (fixedVectors π (J).toSubgroup) := Submodule.nontrivial_iff_ne_bot.mpr hfix
  let : FiniteDimensional ℂ (fixedVectors π (J).toSubgroup) := hA.2 J
  rw [finiteSphericalTest_one, distribution_characteristic_of_mass_one _ _ _ _ _
    (finiteIntegralHaar_self K (r + 1) v)]
  exact_mod_cast (Module.finrank_pos (R := ℂ) (M := fixedVectors π (J).toSubgroup)).ne'

/-- For an actual spherical spectrum, the character given by the ratios of ordinary traces
is its Satake character. -/
def CuspidalLocalSphericalTraceStatement : Prop :=
  R.IsIrreducible → ∀ hA : R.IsAdmissible, R.HasSphericalHeckeSpectrum a →
  ∀ χ : SphericalHeckeAlgebra (CompletionPadic.padicField v) r →ₐ[ℂ] ℂ,
    (∀ h : SphericalHeckeAlgebra (CompletionPadic.padicField v) r,
      Character.distribution μ π hA (finiteSphericalTest v r h) =
        Character.distribution μ π hA (finiteSphericalTest v r 1) * χ h) →
    IsSatakeCharacter (CompletionPadic.padicField v) r a χ

/-- Compare the ratio formula with the action of the spherical Hecke algebra on the fixed
space, and cancel the nonzero unit trace. -/
theorem cuspidalLocalSphericalTrace : CuspidalLocalSphericalTraceStatement v r R a := by
  intro hI hA ha χ hχ
  obtain ⟨χ', hSat, _, hScale⟩ := localSphericalCharacter R hI hA a ha False False.elim
  have hEq : χ = χ' := by
    apply AlgHom.ext
    intro h
    let unit := TestFunction.characteristic (J).isClopen (FiniteAdelicGL.isCompact_localIntegral K (r + 1) v)
    have ht := ((hScale h).scaling μ (finiteIntegralHaar_self K (r + 1) v)
      (finiteSphericalTest v r h) unit (fun _ => rfl) (fun _ => rfl)).2 hA 1
    have ht' : Character.distribution μ π hA (finiteSphericalTest v r h) =
        χ' h * Character.distribution μ π hA (finiteSphericalTest v r 1) := by
      rw [finiteSphericalTest_one v r]
      simpa only [twistedDistribution_one] using ht
    exact mul_left_cancel₀ (localSpherical_unitTrace_ne_zero v r R a hA ha)
      ((hχ h).symm.trans (ht'.trans (mul_comm _ _)))
  exact hEq.symm ▸ hSat

end Langlands.TraceFormula
