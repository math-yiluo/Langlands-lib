import Langlands.TraceFormula.UnramifiedUnitConcordanceLevel

/-! # Concordant unit tests outside a level above which the extension is unramified

If every place of `L` above each finite place of `K` outside a finite set `s` has ramification
index one, the normalized local integral indicators match at every finite place outside `s`
(`UnitConcordanceOutsideLevel`). The local argument is the one of
`Langlands.TraceFormula.UnramifiedUnitConcordanceLevel`, whose lemmas are private there; this
module repeats them and states the result for the given level. See the paired Markdown.
-/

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

private def unitConcordanceAtLevelAt (t : TopologicalSpace Fv) (ht : @IsTopologicalRing Fv t _) : Prop :=
  letI := t
  letI := ht
  letI : Algebra Fv Ev := LocalBaseChangeAlgebra.algebra K L (Sum.inr v)
  ∀ (μF : Measure GF) (μE : Measure GE), μF.IsHaarMeasure → μE.IsHaarMeasure →
    μF JF = 1 → μE JE = 1 →
    AreConcordant (F := Fv) (E := Ev) (localGalois K L σ (Sum.inr v)) l μF μE (Set.indicator JE 1) (Set.indicator JF 1)

private theorem unitConcordanceAtLevelAt_padic (hσ : IsCyclicAlgebra σ l)
    (hunram : ∀ q : FinitePlacesAbove L v, q.1.asIdeal.ramificationIdx (𝓞 K) = 1) :
    unitConcordanceAtLevelAt K L r σ l v (CompletionPadic.padicField v).canonicalTopologicalData.topology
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

private theorem unitConcordanceAtLevelAt_completion (hσ : IsCyclicAlgebra σ l)
    (hunram : ∀ q : FinitePlacesAbove L v, q.1.asIdeal.ramificationIdx (𝓞 K) = 1) :
    unitConcordanceAtLevelAt K L r σ l v (inferInstanceAs (TopologicalSpace Fv)) inferInstance := by
  have htop (t₁ t₂ : TopologicalSpace Fv) (h : t₁ = t₂)
      (h₁ : @IsTopologicalRing Fv t₁ _) (h₂ : @IsTopologicalRing Fv t₂ _) :
      unitConcordanceAtLevelAt K L r σ l v t₁ h₁ ↔ unitConcordanceAtLevelAt K L r σ l v t₂ h₂ := by
    subst t₂
    rfl
  exact (htop _ _ (CompletionPadic.completion_topology_eq v) _ _).mpr
    (unitConcordanceAtLevelAt_padic K L r σ l v hσ hunram)

end Local

/-- **Unit concordance outside a level.** If every place of `L` above every finite place of `K`
outside the finite set `s` has ramification index one, the normalized local integral indicators
are concordant at every finite place outside `s`. -/
theorem unitConcordanceOutsideLevel_of_unramified (hσ : IsCyclicAlgebra σ l)
    (s : Finset (Langlands.Global.FinitePlace K))
    (hs : ∀ v : Langlands.Global.FinitePlace K, v ∉ s →
      ∀ q : FinitePlacesAbove L v, q.1.asIdeal.ramificationIdx (𝓞 K) = 1) :
    UnitConcordanceOutsideLevel K L r s σ l := by
  intro v hv
  have hvs : v ∉ s := fun h ↦ hv ((finite_mem_numberFieldLevelPlaces K s v).mpr h)
  exact unitConcordanceAtLevelAt_completion K L r σ l v hσ (hs v hvs)

/-- The finite places of `K` above which some place of `L` is ramified. -/
def ramifiedFinitePlaces : Finset (Langlands.Global.FinitePlace K) :=
  (Filter.eventually_cofinite.1 (eventually_ramificationIdx_eq_one K L)).toFinset

omit [FiniteDimensional K L] in
open Classical in
/-- Outside `s ∪ ramifiedFinitePlaces K L`, every place above has ramification index one. -/
theorem ramificationIdx_eq_one_of_notMem_union_ramified
    (s : Finset (Langlands.Global.FinitePlace K)) (v : Langlands.Global.FinitePlace K)
    (hv : v ∉ s ∪ ramifiedFinitePlaces K L) (q : FinitePlacesAbove L v) :
    q.1.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  by_contra h
  apply hv
  refine Finset.mem_union_right s ?_
  rw [ramifiedFinitePlaces, Set.Finite.mem_toFinset]
  exact fun h₀ ↦ h (h₀ q.1 q.2)

omit [FiniteDimensional K L] in
open Classical in
/-- A place outside `s` at which every place above has ramification index one is outside
`s ∪ ramifiedFinitePlaces K L`. -/
theorem notMem_union_ramified (s : Finset (Langlands.Global.FinitePlace K))
    (v : Langlands.Global.FinitePlace K) (hv : v ∉ s)
    (hunram : ∀ q : FinitePlacesAbove L v, q.1.asIdeal.ramificationIdx (𝓞 K) = 1) :
    v ∉ s ∪ ramifiedFinitePlaces K L := by
  intro h
  rcases Finset.mem_union.mp h with h | h
  · exact hv h
  · rw [ramifiedFinitePlaces, Set.Finite.mem_toFinset] at h
    exact h (fun q hq ↦ hunram ⟨q, hq⟩)

end Langlands.TraceFormula
