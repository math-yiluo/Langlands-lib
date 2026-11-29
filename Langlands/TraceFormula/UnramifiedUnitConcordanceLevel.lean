import Langlands.TraceFormula.UniformMatchedSmoothingTrace
import Langlands.TraceFormula.LocalUnramifiedUnitConcordance
import Langlands.BaseChange.UnitFundamentalLemma
import Langlands.Global.FiniteAdelicGL.PadicComparison

/-! # An enlarged level with concordant unramified unit tests -/

noncomputable section

universe u

open MeasureTheory NumberField
open Langlands.BaseChange Langlands.Correspondence Langlands.Unramified
open Langlands.Global Langlands.Global.AdelicFunctoriality
open scoped NumberField Langlands.TraceFormula.PlaceCompletion

namespace Langlands.TraceFormula

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    MeasurableSpace (GeneralLinear n R) := borel _
private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    BorelSpace (GeneralLinear n R) := ⟨rfl⟩

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (r : ℕ)
  (σ : L ≃ₐ[K] L) (l : ℕ)

section Local

variable (v : Langlands.Global.FinitePlace K)

local notation "Fv" => v.adicCompletion K
local notation "Ev" => LocalBaseChangeAlgebra K L (Sum.inr v)
local notation "GF" => GeneralLinear (r + 1) Fv
local notation "GE" => GeneralLinear (r + 1) Ev
local notation "JF" => (FiniteAdelicGL.localIntegral K (r + 1) v : Set GF)
local notation "JE" => (Langlands.GeneralLinearGroup.integralSubgroup (Fin (r + 1))
  (localIntegers K L v) : Set GE)

private def unitConcordanceAt (t : TopologicalSpace Fv) (ht : @IsTopologicalRing Fv t _) : Prop :=
  letI := t
  letI := ht
  letI : Algebra Fv Ev := LocalBaseChangeAlgebra.algebra K L (Sum.inr v)
  ∀ (μF : Measure GF) (μE : Measure GE), μF.IsHaarMeasure → μE.IsHaarMeasure →
    μF JF = 1 → μE JE = 1 →
    AreConcordant (F := Fv) (E := Ev) (localGalois K L σ (Sum.inr v)) l μF μE (Set.indicator JE 1) (Set.indicator JF 1)

private theorem unitConcordanceAt_padic (hσ : IsCyclicAlgebra σ l)
    (hunram : ∀ q : FinitePlacesAbove L v, q.1.asIdeal.ramificationIdx (𝓞 K) = 1) :
    unitConcordanceAt K L r σ l v (CompletionPadic.padicField v).canonicalTopologicalData.topology
      (by
        let F := CompletionPadic.padicField v
        let : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
        let := heckeFieldValuativeRel F
        let := heckeFieldLocalField F
        exact inferInstanceAs (IsTopologicalRing F.Carrier)) := by
  intro μF μE hF hE hvF hvE
  let F := CompletionPadic.padicField v
  let : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
  let := heckeFieldValuativeRel F
  let := heckeFieldLocalField F
  let : μF.IsHaarMeasure := hF
  let : μE.IsHaarMeasure := hE
  let : LocallyCompactSpace (GeneralLinear (r + 1) F.Carrier) :=
    F.canonicalGeneralLinearLocallyCompactSpace _
  let : SecondCountableTopology (GeneralLinear (r + 1) F.Carrier) :=
    LocalFieldTopology.generalLinear_secondCountableTopology F.Carrier _
  let : (sphericalHaar F r).IsHaarMeasure := sphericalHaar_isHaar F r
  have hJ : JF = (sphericalOpenSubgroup F r : Set (GeneralLinear (r + 1) F.Carrier)) :=
    congrArg (fun H : Subgroup GF ↦ (H : Set GF))
      (FiniteAdelicGL.localIntegral_eq_sphericalSubgroup K v r)
  have hν : μF = sphericalHaar F r := by
    have h := Measure.isMulLeftInvariant_eq_smul μF (sphericalHaar F r)
    have hscale : Measure.haarScalarFactor μF (sphericalHaar F r) = 1 := by
      have hx := congrArg (fun ν : Measure (GeneralLinear (r + 1) F.Carrier) ↦ ν JF) h
      rw [hvF, Measure.smul_apply, hJ, sphericalHaar_self, ENNReal.smul_def, smul_eq_mul,
        mul_one] at hx
      exact_mod_cast hx.symm
    rw [h, hscale, one_smul]
  have hUnit : ⇑(1 : SphericalHeckeAlgebra F r) = Set.indicator JF 1 := by
    funext g
    rw [hJ, ← standardHeckeElement_zero F r, standardHeckeElement_apply,
      standardDiagonal_zero, Hecke.TestFunction.doubleCosetSet_one]
    rfl
  rw [hν, ← hUnit]
  exact localUnramifiedUnitConcordance unitFundamentalLemma K L v σ l r hσ hunram μE hvE

private theorem unitConcordanceAt_completion (hσ : IsCyclicAlgebra σ l)
    (hunram : ∀ q : FinitePlacesAbove L v, q.1.asIdeal.ramificationIdx (𝓞 K) = 1) :
    unitConcordanceAt K L r σ l v (inferInstanceAs (TopologicalSpace Fv)) inferInstance := by
  have htop (t₁ t₂ : TopologicalSpace Fv) (h : t₁ = t₂)
      (h₁ : @IsTopologicalRing Fv t₁ _) (h₂ : @IsTopologicalRing Fv t₂ _) :
      unitConcordanceAt K L r σ l v t₁ h₁ ↔ unitConcordanceAt K L r σ l v t₂ h₂ := by
    subst t₂
    rfl
  exact (htop _ _ (CompletionPadic.completion_topology_eq v) _ _).mpr
    (unitConcordanceAt_padic K L r σ l v hσ hunram)

end Local

/-- Any finite level can be enlarged so that the normalized unit tests match at every omitted
finite place. -/
def UnramifiedUnitConcordanceLevelStatement : Prop :=
  ∀ (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (r : ℕ) (σ : L ≃ₐ[K] L) (l : ℕ),
    IsCyclicAlgebra σ l → ∀ s : Finset (Langlands.Global.FinitePlace K),
    ∃ t : Finset (Langlands.Global.FinitePlace K), s ⊆ t ∧ UnitConcordanceOutsideLevel K L r t σ l

theorem unramifiedUnitConcordanceLevel : UnramifiedUnitConcordanceLevelStatement.{u} := by
  classical
  intro K L _ _ _ _ _ _ r σ l hσ s
  let ramified := (Filter.eventually_cofinite.1 (eventually_ramificationIdx_eq_one K L)).toFinset
  refine ⟨s ∪ ramified, Finset.subset_union_left, ?_⟩
  intro v hv
  have hnot : v ∉ ramified := fun h ↦ hv ((finite_mem_numberFieldLevelPlaces K _ v).mpr
    (Finset.mem_union_right s h))
  have hunram (q : FinitePlacesAbove L v) : q.1.asIdeal.ramificationIdx (𝓞 K) = 1 := by
    by_contra h
    apply hnot
    rw [Set.Finite.mem_toFinset]
    exact fun h₀ ↦ h (h₀ q.1 q.2)
  exact unitConcordanceAt_completion K L r σ l v hσ hunram

end Langlands.TraceFormula
