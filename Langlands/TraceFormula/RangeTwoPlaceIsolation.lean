import Langlands.TraceFormula.TwoPlaceIsolation

/-!
# Isolation of the split places in the comparison with a cuspidal factor at a division place

The version of `Langlands.TraceFormula.TwoPlaceIsolation` without an auxiliary place: the fibre
identity holds for all test functions at the places of a finite set `T₀ ∋ p₁, p₂` other than
`p₁`, `p₂`, and linear independence of characters separates the summands by their local
characters at these places. What remains is an identity of finite sums of products of characters
at `p₁` and `p₂`. The test families are those of `TwoPlaceIsolation` with the auxiliary place
taken equal to `p₁`, where its test is overwritten. See the paired Markdown.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme
open Langlands.HarmonicAnalysis (SchwartzBruhat)

namespace Langlands.TraceFormula

set_option hygiene false in
/-- The `GL_n` group scheme over `E`, for the bound variables `E` and `n`. -/
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of E)

set_option hygiene false in
/-- The unit group scheme `G'` of `A`, for the bound variables `E` and `A`. -/
local notation "Gₐ" => FiniteAlgebraUnits.groupScheme (Module.finBasis E A)

local instance rangeIsolationIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance rangeIsolationSmooth (F : Type) [Field F] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

section Isolation

variable {E : Type} [Field E] [NumberField E] {A : Type} [Ring A] [Algebra E A]
  [FiniteDimensional E A] {n : ℕ}
  {hD : IsConnectedReductive Gₐ} {hG : IsConnectedReductive GLₙ}
  [∀ v : Langlands.Global.FinitePlace E,
    TotallyDisconnectedSpace (PlaceGroupPoints E Gₐ (.inr v))]
  [∀ v : Langlands.Global.FinitePlace E,
    TotallyDisconnectedSpace (PlaceGroupPoints E GLₙ (.inr v))]
  {U' : ∀ i : Place E, Subgroup (PlaceGroupPoints E Gₐ i)}
  {hU' : ∀ p : Langlands.Global.FinitePlace E,
    IsOpen (U' (.inr p) : Set (PlaceGroupPoints E Gₐ (.inr p))) ∧
      IsCompact (U' (.inr p) : Set (PlaceGroupPoints E Gₐ (.inr p)))}
  {p₁ p₂ : Langlands.Global.FinitePlace E}
  {ν₁ : Measure (PlaceGroupPoints E Gₐ (.inr p₁))}
  {ν₂ : Measure (PlaceGroupPoints E Gₐ (.inr p₂))}
  [∀ v, (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ v).IsHaarMeasure]
  {s : ∀ p : Langlands.Global.FinitePlace E, p ≠ p₁ → p ≠ p₂ →
    (FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
      Matrix (Fin n) (Fin n) (FiniteCompletion E p))}
  {μinf₁ : Measure (InfiniteAdelicGroupPoints E Gₐ)}
  {μinf₂ : Measure (InfiniteAdelicGroupPoints E GLₙ)}

set_option maxHeartbeats 6400000 in
open Classical in
/-- **Isolation of the split places.** Let `D₁ (ι₁ k)`, `k ∈ K₁`, and `D₂ (ι₂ k)`, `k ∈ K₂`, be
factorization data of finitely many summands of `L²([G'])` and of `L²([GL_n])`. Suppose that for
all tests `x p` at the places `p` of `T₀` other than `p₁`, `p₂`, the sums of the products over
`T₀` of the local characters at `divisionTestFamily …` and at `splitTestFamily …` (with the
auxiliary place equal to `p₁`) agree. Then for every `k₀ ∈ K₁` the sums of
`Θ_{p₁}(f₁₁) · Θ_{p₂}(f₁₂)` over the `k ∈ K₁`, and of `Θ_{p₁}(f₂₁) · Θ_{p₂}(f₂₂)` over the
`k ∈ K₂`, whose characters at the places of `T₀ \ {p₁, p₂}` are those of `k₀`, agree. -/
theorem rangeTwoPlaceIsolation
    (hU's : ∀ (p : Langlands.Global.FinitePlace E) (h₁ : p ≠ p₁) (h₂ : p ≠ p₂),
      U' (.inr p) = (Langlands.GeneralLinearGroup.integralSubgroup (Fin n)
          (p.adicCompletionIntegers E).toSubring).comap
        ((finiteAlgebraPlaceUnitEquiv E A p).trans
          (Units.mapEquiv (s p h₁ h₂).toRingEquiv.toMulEquiv)).toMonoidHom)
    (hp : p₁ ≠ p₂)
    {I J : Type} {P₁ : I → Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E Gₐ))}
    [∀ i, CompleteSpace (P₁ i)]
    (D₁ : ∀ i, SummandFactorization hD (divisionCompSubgroup E A U' hU') (fun v => (hU' v).2)
      (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂) μinf₁ (P₁ i))
    {P₂ : J → Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E GLₙ))}
    [∀ j, CompleteSpace (P₂ j)]
    (D₂ : ∀ j, SummandFactorization hG (splitIntegralSubgroup E n)
      (isCompact_splitIntegralSubgroup E n) (splitLocalHaar E n) μinf₂ (P₂ j))
    {K₁ K₂ : Type} [Fintype K₁] [Fintype K₂] (ι₁ : K₁ → I) (ι₂ : K₂ → J)
    (T₀ : Finset (Langlands.Global.FinitePlace E)) (hp₁ : p₁ ∈ T₀) (hp₂ : p₂ ∈ T₀)
    (φ₀ : SchwartzBruhat (PlaceGroupPoints E GLₙ (.inr p₁))) (z₀ : (FiniteCompletion E p₁)ˣ)
    (f₁₁ : SchwartzBruhat (PlaceGroupPoints E Gₐ (.inr p₁)))
    (f₁₂ : SchwartzBruhat (PlaceGroupPoints E Gₐ (.inr p₂)))
    (f₂₁ : SchwartzBruhat (PlaceGroupPoints E GLₙ (.inr p₁)))
    (f₂₂ : SchwartzBruhat (PlaceGroupPoints E GLₙ (.inr p₂)))
    (hfib : ∀ x : ∀ p : isolationPlaces T₀ p₁ p₂ p₁,
        SchwartzBruhat (PlaceGroupPoints E GLₙ (.inr p.1)),
      ∑ k, ∏ p ∈ T₀, Character.distribution (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ p)
          ((D₁ (ι₁ k)).ρ p) ((D₁ (ι₁ k)).admissible p)
          (divisionTestFamily A n s
            (splitTestFamily n (isolationPlaces T₀ p₁ p₂ p₁) p₁ p₂ p₁ x φ₀ z₀ f₂₁ f₂₂)
            f₁₁ f₁₂ p) =
        ∑ k, ∏ p ∈ T₀, Character.distribution (splitLocalHaar E n p)
          ((D₂ (ι₂ k)).ρ p) ((D₂ (ι₂ k)).admissible p)
          (splitTestFamily n (isolationPlaces T₀ p₁ p₂ p₁) p₁ p₂ p₁ x φ₀ z₀ f₂₁ f₂₂ p))
    (k₀ : K₁) :
    ∑ k with (∀ p ∈ (Finset.univ : Finset (isolationPlaces T₀ p₁ p₂ p₁)),
          divisionPlaceLabel s p.1 (ne_left_of_mem_isolationPlaces p.2)
              (ne_right_of_mem_isolationPlaces p.2) ((D₁ (ι₁ k)).ρ p.1)
              ((D₁ (ι₁ k)).admissible p.1) =
            divisionPlaceLabel s p.1 (ne_left_of_mem_isolationPlaces p.2)
              (ne_right_of_mem_isolationPlaces p.2) ((D₁ (ι₁ k₀)).ρ p.1)
              ((D₁ (ι₁ k₀)).admissible p.1)),
      Character.distribution (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ p₁) ((D₁ (ι₁ k)).ρ p₁)
          ((D₁ (ι₁ k)).admissible p₁) f₁₁ *
        Character.distribution (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ p₂) ((D₁ (ι₁ k)).ρ p₂)
          ((D₁ (ι₁ k)).admissible p₂) f₁₂ =
      ∑ k with (∀ p ∈ (Finset.univ : Finset (isolationPlaces T₀ p₁ p₂ p₁)),
          Character.distribution (splitLocalHaar E n p.1) ((D₂ (ι₂ k)).ρ p.1)
              ((D₂ (ι₂ k)).admissible p.1) =
            divisionPlaceLabel s p.1 (ne_left_of_mem_isolationPlaces p.2)
              (ne_right_of_mem_isolationPlaces p.2) ((D₁ (ι₁ k₀)).ρ p.1)
              ((D₁ (ι₁ k₀)).admissible p.1)),
      Character.distribution (splitLocalHaar E n p₁) ((D₂ (ι₂ k)).ρ p₁)
          ((D₂ (ι₂ k)).admissible p₁) f₂₁ *
        Character.distribution (splitLocalHaar E n p₂) ((D₂ (ι₂ k)).ρ p₂)
          ((D₂ (ι₂ k)).admissible p₂) f₂₂ := by
  have hp₂' : p₂ ∈ T₀.erase p₁ := Finset.mem_erase.mpr ⟨Ne.symm hp, hp₂⟩
  have hiso : isolationPlaces T₀ p₁ p₂ p₁ = (T₀.erase p₁).erase p₂ :=
    Finset.erase_eq_of_notMem fun h =>
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h)) rfl
  have hprod : ∀ g : Langlands.Global.FinitePlace E → ℂ, ∏ p ∈ T₀, g p =
      g p₁ * (g p₂ * ∏ p : isolationPlaces T₀ p₁ p₂ p₁, g p.1) := by
    intro g
    rw [Finset.prod_coe_sort (isolationPlaces T₀ p₁ p₂ p₁) g, hiso,
      Finset.mul_prod_erase (T₀.erase p₁) g hp₂', Finset.mul_prod_erase T₀ g hp₁]
  have key := sum_twoFamilyLabelFibre_eq
    (X := fun p : isolationPlaces T₀ p₁ p₂ p₁ =>
      SchwartzBruhat (PlaceGroupPoints E GLₙ (.inr p.1)))
    (Z := Unit)
    (fun p k => divisionPlaceLabel s p.1 (ne_left_of_mem_isolationPlaces p.2)
      (ne_right_of_mem_isolationPlaces p.2) ((D₁ (ι₁ k)).ρ p.1) ((D₁ (ι₁ k)).admissible p.1))
    (fun p k => Character.distribution (splitLocalHaar E n p.1) ((D₂ (ι₂ k)).ρ p.1)
      ((D₂ (ι₂ k)).admissible p.1))
    (fun _ d => ⇑d) ?_ Finset.univ
    (fun _ => 1) (fun _ => 1)
    (fun k => Character.distribution (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ p₁)
        ((D₁ (ι₁ k)).ρ p₁) ((D₁ (ι₁ k)).admissible p₁) f₁₁ *
      Character.distribution (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ p₂)
        ((D₁ (ι₁ k)).ρ p₂) ((D₁ (ι₁ k)).admissible p₂) f₁₂)
    (fun _ => 1)
    (fun k => Character.distribution (splitLocalHaar E n p₁) ((D₂ (ι₂ k)).ρ p₁)
        ((D₂ (ι₂ k)).admissible p₁) f₂₁ *
      Character.distribution (splitLocalHaar E n p₂) ((D₂ (ι₂ k)).ρ p₂)
        ((D₂ (ι₂ k)).admissible p₂) f₂₂)
    (fun _ => 1) ?_ k₀
  · simpa only [mul_one, and_true, Finset.sum_filter] using key
  · intro p
    exact Character.linearIndependent_range_distribution_sum (splitLocalHaar E n p.1)
      (fun k => (D₁ (ι₁ k)).V p.1)
      (fun k => ((D₁ (ι₁ k)).ρ p.1).comp (divisionSplitLocalEquiv E A n p.1
        (s p.1 (ne_left_of_mem_isolationPlaces p.2)
          (ne_right_of_mem_isolationPlaces p.2))).symm.toMonoidHom)
      (fun k => isAdmissible_comp_continuousMulEquiv _ _ ((D₁ (ι₁ k)).admissible p.1))
      (fun k => (isIrreducible_comp_continuousMulEquiv_iff _ _).mpr
        ((D₁ (ι₁ k)).irreducible p.1))
      (fun k => (D₂ (ι₂ k)).V p.1) (fun k => (D₂ (ι₂ k)).ρ p.1)
      (fun k => (D₂ (ι₂ k)).admissible p.1) (fun k => (D₂ (ι₂ k)).irreducible p.1)
  · intro _ x
    have h := hfib x
    have hd₁ : ∀ k, Character.distribution (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ p₁)
        ((D₁ (ι₁ k)).ρ p₁) ((D₁ (ι₁ k)).admissible p₁)
        (divisionTestFamily A n s (splitTestFamily n (isolationPlaces T₀ p₁ p₂ p₁) p₁ p₂ p₁ x
          φ₀ z₀ f₂₁ f₂₂) f₁₁ f₁₂ p₁) =
        Character.distribution (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ p₁)
          ((D₁ (ι₁ k)).ρ p₁) ((D₁ (ι₁ k)).admissible p₁) f₁₁ := fun k => by
      rw [divisionTestFamily_left s _ f₁₁ f₁₂ hp]
    have hd₂ : ∀ k, Character.distribution (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ p₂)
        ((D₁ (ι₁ k)).ρ p₂) ((D₁ (ι₁ k)).admissible p₂)
        (divisionTestFamily A n s (splitTestFamily n (isolationPlaces T₀ p₁ p₂ p₁) p₁ p₂ p₁ x
          φ₀ z₀ f₂₁ f₂₂) f₁₁ f₁₂ p₂) =
        Character.distribution (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ p₂)
          ((D₁ (ι₁ k)).ρ p₂) ((D₁ (ι₁ k)).admissible p₂) f₁₂ := fun k => by
      rw [divisionTestFamily_right s _ f₁₁ f₁₂]
    have hdP : ∀ k (p : isolationPlaces T₀ p₁ p₂ p₁),
        Character.distribution (divisionLocalHaar E A U' hU' p₁ p₂ ν₁ ν₂ p.1)
          ((D₁ (ι₁ k)).ρ p.1) ((D₁ (ι₁ k)).admissible p.1)
          (divisionTestFamily A n s (splitTestFamily n (isolationPlaces T₀ p₁ p₂ p₁) p₁ p₂ p₁ x
            φ₀ z₀ f₂₁ f₂₂) f₁₁ f₁₂ p.1) =
        divisionPlaceLabel s p.1 (ne_left_of_mem_isolationPlaces p.2)
          (ne_right_of_mem_isolationPlaces p.2) ((D₁ (ι₁ k)).ρ p.1)
          ((D₁ (ι₁ k)).admissible p.1) (x p) := fun k p => by
      rw [divisionTestFamily_of_ne s _ f₁₁ f₁₂ (ne_left_of_mem_isolationPlaces p.2)
          (ne_right_of_mem_isolationPlaces p.2),
        distribution_pullback_comp_symm _ _ _
          (measurePreserving_divisionSplitLocalEquiv n U' hU' ν₁ ν₂ s hU's p.1 _ _),
        splitTestFamily_of_mem _ _ _ _ _ _ p.2 (ne_left_of_mem_isolationPlaces p.2)
          (ne_right_of_mem_isolationPlaces p.2) (ne_aux_of_mem_isolationPlaces p.2)]
    have hs₁ : ∀ k, Character.distribution (splitLocalHaar E n p₁) ((D₂ (ι₂ k)).ρ p₁)
        ((D₂ (ι₂ k)).admissible p₁)
        (splitTestFamily n (isolationPlaces T₀ p₁ p₂ p₁) p₁ p₂ p₁ x φ₀ z₀ f₂₁ f₂₂ p₁) =
        Character.distribution (splitLocalHaar E n p₁) ((D₂ (ι₂ k)).ρ p₁)
          ((D₂ (ι₂ k)).admissible p₁) f₂₁ := fun k => by
      rw [splitTestFamily_left _ _ _ _ _ _ hp]
    have hs₂ : ∀ k, Character.distribution (splitLocalHaar E n p₂) ((D₂ (ι₂ k)).ρ p₂)
        ((D₂ (ι₂ k)).admissible p₂)
        (splitTestFamily n (isolationPlaces T₀ p₁ p₂ p₁) p₁ p₂ p₁ x φ₀ z₀ f₂₁ f₂₂ p₂) =
        Character.distribution (splitLocalHaar E n p₂) ((D₂ (ι₂ k)).ρ p₂)
          ((D₂ (ι₂ k)).admissible p₂) f₂₂ := fun k => by
      rw [splitTestFamily_right]
    have hsP : ∀ k (p : isolationPlaces T₀ p₁ p₂ p₁),
        Character.distribution (splitLocalHaar E n p.1) ((D₂ (ι₂ k)).ρ p.1)
          ((D₂ (ι₂ k)).admissible p.1)
          (splitTestFamily n (isolationPlaces T₀ p₁ p₂ p₁) p₁ p₂ p₁ x φ₀ z₀ f₂₁ f₂₂ p.1) =
        Character.distribution (splitLocalHaar E n p.1) ((D₂ (ι₂ k)).ρ p.1)
          ((D₂ (ι₂ k)).admissible p.1) (x p) := fun k p => by
      rw [splitTestFamily_of_mem _ _ _ _ _ _ p.2 (ne_left_of_mem_isolationPlaces p.2)
        (ne_right_of_mem_isolationPlaces p.2) (ne_aux_of_mem_isolationPlaces p.2)]
    rw [Finset.sum_congr rfl fun k _ => hprod _, Finset.sum_congr rfl fun k _ => hprod _] at h
    simp only [hd₁, hd₂, hdP, hs₁, hs₂, hsP] at h
    refine Eq.trans ?_ (h.trans ?_)
    · exact Finset.sum_congr rfl fun k _ => by simp only [MonoidHom.one_apply]; ring
    · exact Finset.sum_congr rfl fun k _ => by simp only [MonoidHom.one_apply]; ring

end Isolation

end Langlands.TraceFormula
