import Langlands.BaseChange.UnitFundamentalLemma
import Langlands.TraceFormula.LocalUnramifiedUnitConcordance
import Langlands.Representation.Hecke.DoubleCosetSandwich

/-! # Unit concordance outside a finite set of places -/

noncomputable section

open MeasureTheory

namespace Langlands.TraceFormula

open Langlands.BaseChange Langlands.Correspondence Langlands.Global
open Langlands.Global.AdelicFunctoriality Langlands.Unramified
open scoped NumberField

universe u

set_option hygiene false in
local notation "A" => FiniteCompletion K place

set_option hygiene false in
local notation "B" => LocalBaseChangeAlgebra K L (.inr place)

private local instance (K L : Type u) [Field K] [Field L] [NumberField K] [Algebra K L]
    (place : FinitePlace K) :
    Algebra A B := LocalBaseChangeAlgebra.algebra K L (.inr place)

private local instance {R : Type u} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    MeasurableSpace (GeneralLinear n R) := borel _

private local instance {R : Type u} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    BorelSpace (GeneralLinear n R) := ⟨rfl⟩

set_option hygiene false in
local notation "lowerIntegral" => GeneralLinearGroup.integralSubgroup (Fin (r + 1))
  (place.adicCompletionIntegers K).toSubring

set_option hygiene false in
local notation "upperIntegral" => GeneralLinearGroup.integralSubgroup (Fin (r + 1))
  (localIntegers K L place)

set_option backward.isDefEq.respectTransparency false in
private theorem unit_concordance_at_topology
    (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (place : FinitePlace K)
    (sigma : L ≃ₐ[K] L) (degree r : ℕ) (hCyclic : IsCyclicAlgebra sigma degree)
    (hUnramified : ∀ q : FinitePlacesAbove L place, q.1.asIdeal.ramificationIdx (𝓞 K) = 1)
    (topology : TopologicalSpace A)
    (hTopology : topology = (CompletionPadic.padicField place).canonicalTopologicalData.topology) :
    letI : TopologicalSpace A := topology
    ∀ [IsTopologicalRing A] (lowerHaar : Measure (GeneralLinear (r + 1) A))
      (upperHaar : Measure (GeneralLinear (r + 1) B))
      [lowerHaar.IsHaarMeasure] [upperHaar.IsHaarMeasure],
      lowerHaar lowerIntegral = 1 → upperHaar upperIntegral = 1 →
      AreConcordant (F := A) (localGalois K L sigma (.inr place)) degree lowerHaar upperHaar
        ((upperIntegral : Set _).indicator 1) ((lowerIntegral : Set _).indicator 1) := by
  subst topology
  intro _ lowerHaar upperHaar _ _ hLowerMass hUpperMass
  let F := CompletionPadic.padicField place
  let : TopologicalSpace A := F.canonicalTopologicalData.topology
  let : ValuativeRel A := F.canonicalTopologicalData.valuativeRel
  let : IsNonarchimedeanLocalField A := F.canonicalTopologicalData.localField
  let : TopologicalSpace (GeneralLinear (r + 1) A) := F.canonicalGeneralLinearTopology (r + 1)
  let : IsTopologicalGroup (GeneralLinear (r + 1) A) :=
    F.canonicalGeneralLinearTopologicalGroup (r + 1)
  let : LocallyCompactSpace (GeneralLinear (r + 1) A) :=
    F.canonicalGeneralLinearLocallyCompactSpace (r + 1)
  let : SecondCountableTopology (GeneralLinear (r + 1) A) :=
    LocalFieldTopology.generalLinear_secondCountableTopology A (r + 1)
  let : MeasurableSpace (GeneralLinear (r + 1) A) := borel _
  let : BorelSpace (GeneralLinear (r + 1) A) := ⟨rfl⟩
  let reference : Measure (GeneralLinear (r + 1) A) := sphericalHaar F r
  let : reference.IsHaarMeasure := sphericalHaar_isHaar F r
  have hSubgroup : sphericalSubgroup F r = lowerIntegral := by
    ext point
    change point ∈ Conductor.integralSubgroup F.canonicalTopologicalData.Integers r ↔
      point ∈ lowerIntegral
    rw [Conductor.mem_integralSubgroup, GeneralLinearGroup.mem_integralSubgroup]
    change _ ↔ (∀ i j, point i j ∈ place.adicCompletionIntegers K) ∧
      (∀ i j, point⁻¹ i j ∈ place.adicCompletionIntegers K)
    simp only [← F.canonicalTopologicalData.canonicalNorm_le_one_iff_mem_integers,
      CompletionPadic.mem_adicCompletionIntegers_iff place]
    rfl
  have hReferenceMass : reference lowerIntegral = 1 :=
    hSubgroup ▸ sphericalHaar_self F r
  have hScale := Measure.isMulLeftInvariant_eq_smul lowerHaar reference
  have hScaleOne : Measure.haarScalarFactor lowerHaar reference = 1 := by
    have h := congrArg (fun μ : Measure (GeneralLinear (r + 1) A) => μ lowerIntegral) hScale
    simp only [hLowerMass, hReferenceMass, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul,
      mul_one] at h
    exact_mod_cast h.symm
  have hHaar : lowerHaar = sphericalHaar F r := by
    rwa [hScaleOne, one_smul] at hScale
  have hOne : (⇑(1 : SphericalHeckeAlgebra F r)) = (lowerIntegral : Set _).indicator 1 := by
    funext x
    rw [Hecke.HeckeAlgebra.Corner.one_apply, sphericalHaar_real_self, Complex.ofReal_one,
      inv_one, one_mul]
    exact congrArg (fun U : Subgroup (GeneralLinear (r + 1) A) =>
      (U : Set _).indicator (fun _ => (1 : ℂ)) x) hSubgroup
  rw [hHaar, ← hOne]
  exact localUnramifiedUnitConcordance unitFundamentalLemma K L place sigma degree r
    hCyclic hUnramified upperHaar hUpperMass

/-- At almost every finite place the integral subgroup indicators concord for
any two Haar measures with those subgroups of mass one. -/
def CofiniteUnitConcordanceStatement : Prop :=
  ∀ (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [FiniteDimensional K L]
    (sigma : L ≃ₐ[K] L) (degree r : ℕ), IsCyclicAlgebra sigma degree →
    ∀ᶠ place : FinitePlace K in Filter.cofinite,
      ∀ (lowerHaar : Measure (GeneralLinear (r + 1) A))
        (upperHaar : Measure (GeneralLinear (r + 1) B))
        [lowerHaar.IsHaarMeasure] [upperHaar.IsHaarMeasure],
        lowerHaar lowerIntegral = 1 → upperHaar upperIntegral = 1 →
        AreConcordant (F := A) (localGalois K L sigma (.inr place)) degree lowerHaar upperHaar
          ((upperIntegral : Set _).indicator 1) ((lowerIntegral : Set _).indicator 1)

theorem cofiniteUnitConcordance : CofiniteUnitConcordanceStatement.{u} := by
  intro K L _ _ _ _ _ _ sigma degree r hCyclic
  filter_upwards [eventually_ramificationIdx_eq_one K L] with place hPlace
  exact unit_concordance_at_topology K L place sigma degree r hCyclic
    (fun q => hPlace q.1 q.2) inferInstance (CompletionPadic.completion_topology_eq place)

end Langlands.TraceFormula
