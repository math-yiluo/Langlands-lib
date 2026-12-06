import Langlands.Automorphic.Unramified.InducedEulerGaloisInvariance
import Langlands.Global.AdelicFunctoriality.LocalDegree
import Langlands.Global.Factors.HeckeFiniteRamification
import Langlands.TraceFormula.GeneralLinearBaseChangeGoodPlaces
import Langlands.Global.Factors.NumberFieldEquationGrouping

/-! # The finite level in a cyclic induction comparison -/

noncomputable section

universe uF uE

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

open IsDedekindDomain Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Unramified
open scoped NumberField

namespace Langlands.TraceFormula

variable {F : Type uF} [Field F] [NumberField F] {E : Type uE} [Field E] [NumberField E] [Algebra F E]

/-- The finite set of upper places over a finite base level. -/
def cyclicInductionUpperLevel (S : Finset (FinitePlace F)) : Finset (FinitePlace E) :=
  Langlands.Global.FunctionalEquationComparison.finitePlacesOver (E := E) S

/-- For an upper place in a specified fibre, membership in the lifted level is membership
of its base place. -/
theorem mem_cyclicInductionUpperLevel (S : Finset (FinitePlace F))
    {p : FinitePlace F} (w : FinitePlacesAbove E p) :
    w.1 ∈ cyclicInductionUpperLevel (E := E) S ↔ p ∈ S := by
  simp only [cyclicInductionUpperLevel, Langlands.Global.FunctionalEquationComparison.mem_finitePlacesOver,
    finitePlacesAbove_under p w]

private theorem eventually_lt_residuePrime (n : ℕ) :
    ∀ᶠ p : FinitePlace F in Filter.cofinite, n < CompletionPadic.residuePrime p := by
  classical
  let r : FinitePlace ℚ → ℕ := fun p => (Rat.HeightOneSpectrum.primesEquiv p).1
  have hr : Function.Injective r := fun _ _ h => Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h)
  have hs : {p : FinitePlace ℚ | r p ≤ n}.Finite :=
    (Set.finite_le_nat n).preimage hr.injOn
  have hFin : {p : FinitePlace F | CompletionPadic.residuePrime p ≤ n}.Finite := by
    change {p : FinitePlace F | r (CompletionPadic.rationalPlace p) ≤ n}.Finite
    apply ((cyclicInductionUpperLevel (E := F) hs.toFinset : Finset (FinitePlace F)) :
      Set (FinitePlace F)).toFinite.subset
    intro p hp
    change p ∈ cyclicInductionUpperLevel (E := F) hs.toFinset
    apply (mem_cyclicInductionUpperLevel hs.toFinset
      (⟨p, CompletionPadic.liesOver_rationalPlace p⟩ : FinitePlacesAbove F (CompletionPadic.rationalPlace p))).mpr
    exact hs.mem_toFinset.mpr hp
  exact Filter.eventually_cofinite.mpr (by simpa only [Set.mem_ofPred_eq, not_lt] using hFin)

set_option maxHeartbeats 3200000 in
/-- A finite level can contain any prescribed base and upper exceptions, the ramification
of the extension and the determinant character, the small residue characteristics,
and the places failing integrality of a chosen scalar or its inverse. -/
def CyclicInductionFiniteLevelStatement : Prop :=
  ∀ (T : Finset (FinitePlace F)) (U : Finset (FinitePlace E))
    (χ : HeckeCharacter F) (e₀ : E) (n : ℕ),
    ∃ S : Finset (FinitePlace F), T ⊆ S ∧ U ⊆ cyclicInductionUpperLevel (E := E) S ∧
      ∀ p ∉ S, χ.IsUnramifiedAt p ∧ n < CompletionPadic.residuePrime p ∧
        ∀ w : FinitePlacesAbove E p, w.1.asIdeal.ramificationIdx (𝓞 F) = 1 ∧
          algebraMap E (FiniteCompletion E w.1) e₀ ∈ w.1.adicCompletionIntegers E ∧
          algebraMap E (FiniteCompletion E w.1) e₀⁻¹ ∈ w.1.adicCompletionIntegers E

set_option maxHeartbeats 4000000 in
theorem cyclicInductionFiniteLevel : CyclicInductionFiniteLevelStatement (F := F) (E := E) := by
  classical
  intro T U χ e₀ n
  obtain ⟨V, hχ⟩ := HeckeFunctionalEquation.exists_finset_isUnramifiedAt F χ
  have hInt := (eventually_algebraMap_mem_placeIntegers E e₀).and
    (eventually_algebraMap_mem_placeIntegers E e₀⁻¹)
  let W := (Filter.eventually_cofinite.mp hInt).toFinset
  have h : ∀ᶠ p : FinitePlace F in Filter.cofinite,
      χ.IsUnramifiedAt p ∧ n < CompletionPadic.residuePrime p ∧
        ∀ w : FinitePlacesAbove E p, w.1.asIdeal.ramificationIdx (𝓞 F) = 1 ∧
          algebraMap E (FiniteCompletion E w.1) e₀ ∈ w.1.adicCompletionIntegers E ∧
          algebraMap E (FiniteCompletion E w.1) e₀⁻¹ ∈ w.1.adicCompletionIntegers E := by
    filter_upwards [V.eventually_cofinite_notMem, eventually_lt_residuePrime (F := F) n,
      eventually_ramificationIdx_eq_one F E, SpectralSystem.eventually_avoidsAbove (F := F) W]
      with p hp hlarge hram hW
    refine ⟨hχ p hp, hlarge, fun w => ⟨hram w.1 w.2, ?_⟩⟩
    have hn := hW w
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hn
    exact hn
  let B := (Filter.eventually_cofinite.mp h).toFinset
  let S := (T ∪ U.image (HeightOneSpectrum.under (𝓞 F))) ∪ B
  refine ⟨S, fun p hp => Finset.mem_union_left _ (Finset.mem_union_left _ hp), ?_, ?_⟩
  · intro w hw
    let p : FinitePlace F := w.under (𝓞 F)
    let q : FinitePlacesAbove E p := ⟨w, Ideal.over_under w.asIdeal⟩
    exact (mem_cyclicInductionUpperLevel S q).mpr
      (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)))
  · intro p hp
    have hb : p ∉ B := fun hb => hp (Finset.mem_union_right _ hb)
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hb
    exact hb

end Langlands.TraceFormula
