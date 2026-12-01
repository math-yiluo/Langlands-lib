import Langlands.TraceFormula.PositiveAverageAwayComparison
import Langlands.TraceFormula.ChartedNormOneDecomposition

/-!
# Haar volumes of product sets through the canonical norm-one decomposition

For a connected reductive group scheme over a number field, the Haar measure `Measure.haar`
of the adelic points is the image of the product of the normalized positive Haar measure
`normalizedPositiveHaarMeasure` (the positive Haar measure rescaled so that this holds) and
the Haar measure `Measure.haar` of the norm-one subgroup under `(a, x) ↦ P(a) x`. This module expresses lower Lebesgue
integrals over the adelic points through the lower Lebesgue canonical average
`canonicalNormOneLintegralAverage`, computes that average in the charted two-place coordinates
of the norm-one group, and deduces the Haar volume of a set given by conditions at two finite
places and a condition invariant under the points at those places.
-/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2600
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open scoped CategoryTheory.MonObj ENNReal

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme

variable {F : Type} [Field F] [NumberField F] {H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]

/-- The lower Lebesgue canonical average of a measurable function is measurable. -/
theorem measurable_canonicalNormOneLintegralAverage (hH : IsConnectedReductive H)
    {h : AdelicGroupPoints F H → ℝ≥0∞} (hh : Measurable h) :
    Measurable (canonicalNormOneLintegralAverage F H hH h) := by
  let T := canonicalTorus F H
  let i := canonicalComponent F H
  let : (characterRestrict i).range.FiniteIndex := canonical_finiteIndex F H hH
  have hs := isSplitComponent_canonicalComponent F H
  obtain ⟨I, hI, ⟨e⟩⟩ := hs.1.1.1
  let : Fintype I := Fintype.ofFinite I
  let hi := canonical_characterRestrict_injective F H centralSplitTorusCharacter hH
  let hc := hs.1.2
  let := normalizedPositiveHaarMeasure_sigmaFinite F H T i hi I e hc
  have hm : Measurable (fun p : intrinsicSubgroup F T × normOneSubgroup F H =>
      h (positivePointMap F H T i p.1 * p.2)) :=
    hh.comp (normOneDecomposition F H T i hi I e).toMeasurableEquiv.measurable
  have heq : canonicalNormOneLintegralAverage F H hH h = fun x : normOneSubgroup F H =>
      ∫⁻ a, h (positivePointMap F H T i a * (x : AdelicGroupPoints F H))
        ∂normalizedPositiveHaarMeasure F H T i hi I e hc := by
    funext x
    unfold canonicalNormOneLintegralAverage
    rw [intrinsicPositiveHaarMeasure_eq F H T i hi I e hc hs.1.1.1]
  rw [heq]
  exact hm.lintegral_prod_left'

/-- The lower Lebesgue integral of a measurable function over the adelic points is the integral
over the norm-one subgroup of its lower Lebesgue canonical average. -/
theorem lintegral_haar_eq_canonicalNormOneLintegralAverage (hH : IsConnectedReductive H)
    {h : AdelicGroupPoints F H → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x, h x ∂(Measure.haar : Measure (AdelicGroupPoints F H)) =
      ∫⁻ y, canonicalNormOneLintegralAverage F H hH h y
        ∂(Measure.haar : Measure (normOneSubgroup F H)) := by
  let T := canonicalTorus F H
  let i := canonicalComponent F H
  let : (characterRestrict i).range.FiniteIndex := canonical_finiteIndex F H hH
  have hs := isSplitComponent_canonicalComponent F H
  obtain ⟨I, hI, ⟨e⟩⟩ := hs.1.1.1
  let : Fintype I := Fintype.ofFinite I
  let hi := canonical_characterRestrict_injective F H centralSplitTorusCharacter hH
  let hc := hs.1.2
  let := normalizedPositiveHaarMeasure_sigmaFinite F H T i hi I e hc
  have hm : Measurable (fun p : intrinsicSubgroup F T × normOneSubgroup F H =>
      h (positivePointMap F H T i p.1 * p.2)) :=
    hh.comp (normOneDecomposition F H T i hi I e).toMeasurableEquiv.measurable
  have heq : canonicalNormOneLintegralAverage F H hH h = fun x : normOneSubgroup F H =>
      ∫⁻ a, h (positivePointMap F H T i a * (x : AdelicGroupPoints F H))
        ∂normalizedPositiveHaarMeasure F H T i hi I e hc := by
    funext x
    unfold canonicalNormOneLintegralAverage
    rw [intrinsicPositiveHaarMeasure_eq F H T i hi I e hc hs.1.1.1]
  rw [heq, ← map_normalizedPositiveHaarMeasure_prod F H T i hi I e hc,
    show (⇑(normOneDecomposition F H T i hi I e) :
        intrinsicSubgroup F T × normOneSubgroup F H → AdelicGroupPoints F H) =
      ⇑(normOneDecomposition F H T i hi I e).toMeasurableEquiv from rfl,
    lintegral_map_equiv h (normOneDecomposition F H T i hi I e).toMeasurableEquiv]
  exact lintegral_prod_symm' _ hm

variable {p₁ p₂ : Langlands.Global.FinitePlace F}
  {X₁ X₂ : Type} [Group X₁] [Group X₂] [TopologicalSpace X₁] [TopologicalSpace X₂]

/-- The lower Lebesgue canonical average of `z ↦ f₁(c₁ z_{p₁}) f₂(c₂ z_{p₂}) fw(z)`, with `fw`
invariant under the points at `p₁` and `p₂`, is `f₁ ⊗ f₂ ⊗ W` in the charted coordinates of
the norm-one group, where `W` is the lower Lebesgue canonical average of `fw`, whenever the
value of `f₁ ⊗ f₂` is finite. -/
theorem canonicalNormOneLintegralAverage_charted (hH : IsConnectedReductive H)
    (q : CanonicalNormOneProjection F H) (hne : p₁ ≠ p₂)
    (c₁ : PlaceGroupPoints F H (.inr p₁) ≃ₜ* X₁) (c₂ : PlaceGroupPoints F H (.inr p₂) ≃ₜ* X₂)
    (f₁ : X₁ → ℝ≥0∞) (f₂ : X₂ → ℝ≥0∞) (fw : AdelicGroupPoints F H → ℝ≥0∞)
    (h₁ : ∀ z y, fw (z * finitePlacePointInclusion F H p₁ y) = fw z)
    (h₂ : ∀ z y, fw (z * finitePlacePointInclusion F H p₂ y) = fw z)
    (x : (X₁ × X₂) × normOneAwayTwoFinitePlaces F H p₁ p₂)
    (hfin : f₁ x.1.1 * f₂ x.1.2 ≠ ∞) :
    canonicalNormOneLintegralAverage F H hH
        (fun z => f₁ (c₁ (atPlace F H (.inr p₁) z)) * f₂ (c₂ (atPlace F H (.inr p₂) z)) * fw z)
        (chartedNormOneDecomposition q hne c₁ c₂ x) =
      f₁ x.1.1 * f₂ x.1.2 * canonicalNormOneLintegralAverage F H hH fw x.2.val := by
  let T := canonicalTorus F H
  let i := canonicalComponent F H
  let : (characterRestrict i).range.FiniteIndex := canonical_finiteIndex F H hH
  have hs := isSplitComponent_canonicalComponent F H
  obtain ⟨I, hI, ⟨e⟩⟩ := hs.1.1.1
  let : Fintype I := Fintype.ofFinite I
  let hi := canonical_characterRestrict_injective F H centralSplitTorusCharacter hH
  let hc := hs.1.2
  let ρ := normalizedPositiveHaarMeasure F H T i hi I e hc
  have havg (g : AdelicGroupPoints F H → ℝ≥0∞) :
      canonicalNormOneLintegralAverage F H hH g = fun y : normOneSubgroup F H =>
        ∫⁻ a, g (positivePointMap F H T i a * (y : AdelicGroupPoints F H)) ∂ρ := by
    funext y
    unfold canonicalNormOneLintegralAverage
    rw [intrinsicPositiveHaarMeasure_eq F H T i hi I e hc hs.1.1.1]
  rw [havg, havg]
  let P := positivePointMap F H T i
  let x' : (PlaceGroupPoints F H (.inr p₁) × PlaceGroupPoints F H (.inr p₂)) ×
      normOneAwayTwoFinitePlaces F H p₁ p₂ := ((c₁.symm x.1.1, c₂.symm x.1.2), x.2)
  let D := normOneTwoFinitePlaceDecomposition F H p₁ p₂ q hne
  have hDx : chartedNormOneDecomposition q hne c₁ c₂ x = D x' := rfl
  rw [hDx]
  let d : AdelicGroupPoints F H := twoFinitePlaceInclusion F H p₁ p₂ hne x'.1
  let z : AdelicGroupPoints F H := x.2.val.val
  have hker : (q.proj d : AdelicGroupPoints F H) * d⁻¹ ∈ canonicalSubgroup F H := by
    rw [← q.ker_eq]
    change q.proj ((q.proj d : AdelicGroupPoints F H) * d⁻¹) = 1
    rw [map_mul, map_inv, q.fixes, mul_inv_cancel]
  rw [canonicalSubgroup_eq_imageSubgroup F H] at hker
  obtain ⟨b, hb, hPb⟩ := hker
  let b' : intrinsicSubgroup F T := ⟨b, hb⟩
  have hPb' : P b' = (q.proj d : AdelicGroupPoints F H) * d⁻¹ := hPb
  have hD : ((D x' : normOneSubgroup F H) : AdelicGroupPoints F H) = P b' * d * z := by
    change (q.proj d : AdelicGroupPoints F H) * z = _
    rw [hPb', inv_mul_cancel_right]
  have hcomm : d * z = z * d :=
    twoFinitePlaceInclusion_commute F H p₁ p₂ hne x'.1 (normOneAwayInclusion F H p₁ p₂ x'.2)
  have htransport (a : intrinsicSubgroup F T) :
      P a * (D x' : AdelicGroupPoints F H) = P (a * b') * z * d := by
    rw [hD, map_mul]
    simp only [mul_assoc, hcomm]
  have hfw (y : AdelicGroupPoints F H)
      (l : PlaceGroupPoints F H (.inr p₁) × PlaceGroupPoints F H (.inr p₂)) :
      fw (y * twoFinitePlaceInclusion F H p₁ p₂ hne l) = fw y := by
    change fw (y * (finitePlacePointInclusion F H p₁ l.1 *
      finitePlacePointInclusion F H p₂ l.2)) = fw y
    rw [← mul_assoc, h₂, h₁]
  have hT : IsSplitTorus T.toGrp := ⟨I, inferInstance, ⟨e⟩⟩
  have hsymm : normOneTwoFinitePlaceProjection F H p₁ p₂ (D x') = x'.1 :=
    congrArg Prod.fst (D.symm_apply_apply x')
  have hq₁ (a : intrinsicSubgroup F T) :
      c₁ (atPlace F H (.inr p₁) (P a * (D x' : AdelicGroupPoints F H))) = x.1.1 := by
    change c₁ (atPlace F H (.inr p₁)
      (positivePointMap F H T i a * (D x' : AdelicGroupPoints F H))) = _
    rw [atPlace_positivePointMap_mul F H T i hT p₁]
    change c₁ (normOneTwoFinitePlaceProjection F H p₁ p₂ (D x')).1 = _
    rw [hsymm]
    exact c₁.apply_symm_apply x.1.1
  have hq₂ (a : intrinsicSubgroup F T) :
      c₂ (atPlace F H (.inr p₂) (P a * (D x' : AdelicGroupPoints F H))) = x.1.2 := by
    change c₂ (atPlace F H (.inr p₂)
      (positivePointMap F H T i a * (D x' : AdelicGroupPoints F H))) = _
    rw [atPlace_positivePointMap_mul F H T i hT p₂]
    change c₂ (normOneTwoFinitePlaceProjection F H p₁ p₂ (D x')).2 = _
    rw [hsymm]
    exact c₂.apply_symm_apply x.1.2
  let := positiveIsTopologicalGroup F T I e
  let := normalizedPositiveHaarMeasure_isMulRightInvariant F H T i hi I e hc
  calc
    _ = ∫⁻ a, f₁ x.1.1 * f₂ x.1.2 * fw (P (a * b') * z) ∂ρ := by
      refine lintegral_congr fun a => ?_
      change f₁ (c₁ (atPlace F H (.inr p₁) (P a * (D x' : AdelicGroupPoints F H)))) *
        f₂ (c₂ (atPlace F H (.inr p₂) (P a * (D x' : AdelicGroupPoints F H)))) *
        fw (P a * (D x' : AdelicGroupPoints F H)) = _
      rw [hq₁ a, hq₂ a, htransport a, hfw]
    _ = _ := by
      rw [lintegral_const_mul' _ _ hfin]
      have hright := lintegral_mul_right_eq_self («μ» := ρ) (fun a => fw (P a * z)) b'
      exact congrArg (fun t => f₁ x.1.1 * f₂ x.1.2 * t) hright

variable [SecondCountableTopology X₂] [MeasurableSpace X₁] [MeasurableSpace X₂] [BorelSpace X₁] [BorelSpace X₂]

/-- The Haar volume of the set of adelic points whose charted components at `p₁` and `p₂` lie
in `V₁` and `V₂` and which lie in a measurable set `B` invariant under the points at `p₁` and
`p₂`, for s-finite measures `m₁`, `m₂`, `μ_J` whose product is carried by the charted
decomposition to the Haar measure of the norm-one group; these factor measures need not be
Haar measures. -/
theorem haar_twoFinitePlaceBox (hH : IsConnectedReductive H)
    (q : CanonicalNormOneProjection F H) (hne : p₁ ≠ p₂)
    (c₁ : PlaceGroupPoints F H (.inr p₁) ≃ₜ* X₁) (c₂ : PlaceGroupPoints F H (.inr p₂) ≃ₜ* X₂)
    (m₁ : Measure X₁) (m₂ : Measure X₂) [SFinite m₁] [SFinite m₂]
    (μJ : Measure (normOneAwayTwoFinitePlaces F H p₁ p₂)) [SFinite μJ]
    (hmap : Measure.map (chartedNormOneDecomposition q hne c₁ c₂) ((m₁.prod m₂).prod μJ) =
      (Measure.haar : Measure (normOneSubgroup F H)))
    {V₁ : Set X₁} {V₂ : Set X₂} (hV₁ : MeasurableSet V₁) (hV₂ : MeasurableSet V₂)
    {B : Set (AdelicGroupPoints F H)} (hB : MeasurableSet B)
    (hB₁ : ∀ z y, z * finitePlacePointInclusion F H p₁ y ∈ B ↔ z ∈ B)
    (hB₂ : ∀ z y, z * finitePlacePointInclusion F H p₂ y ∈ B ↔ z ∈ B) :
    (Measure.haar : Measure (AdelicGroupPoints F H))
        {y | c₁ (atPlace F H (.inr p₁) y) ∈ V₁ ∧ c₂ (atPlace F H (.inr p₂) y) ∈ V₂ ∧ y ∈ B} =
      m₁ V₁ * m₂ V₂ * ∫⁻ j, canonicalNormOneLintegralAverage F H hH (B.indicator 1) j.val ∂μJ := by
  have : SecondCountableTopology (normOneAwayTwoFinitePlaces F H p₁ p₂) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  let Box := {y : AdelicGroupPoints F H |
    c₁ (atPlace F H (.inr p₁) y) ∈ V₁ ∧ c₂ (atPlace F H (.inr p₂) y) ∈ V₂ ∧ y ∈ B}
  have hc₁ : Continuous fun y : AdelicGroupPoints F H => c₁ (atPlace F H (.inr p₁) y) :=
    c₁.continuous.comp (atPlace F H (.inr p₁)).continuous
  have hc₂ : Continuous fun y : AdelicGroupPoints F H => c₂ (atPlace F H (.inr p₂) y) :=
    c₂.continuous.comp (atPlace F H (.inr p₂)).continuous
  have hBox : MeasurableSet Box :=
    (hc₁.measurable hV₁).inter ((hc₂.measurable hV₂).inter hB)
  have hind : Box.indicator (1 : AdelicGroupPoints F H → ℝ≥0∞) = fun z =>
      V₁.indicator 1 (c₁ (atPlace F H (.inr p₁) z)) *
        V₂.indicator 1 (c₂ (atPlace F H (.inr p₂) z)) * B.indicator 1 z := by
    funext z
    by_cases h1 : c₁ (atPlace F H (.inr p₁) z) ∈ V₁ <;>
      by_cases h2 : c₂ (atPlace F H (.inr p₂) z) ∈ V₂ <;> by_cases h3 : z ∈ B <;>
      simp [Box, h1, h2, h3]
  have hw₁ (z : AdelicGroupPoints F H) (y : PlaceGroupPoints F H (.inr p₁)) :
      B.indicator (1 : AdelicGroupPoints F H → ℝ≥0∞) (z * finitePlacePointInclusion F H p₁ y) =
        B.indicator 1 z := by
    by_cases h : z ∈ B
    · rw [Set.indicator_of_mem ((hB₁ z y).mpr h), Set.indicator_of_mem h]
      rfl
    · rw [Set.indicator_of_notMem (fun h' => h ((hB₁ z y).mp h')), Set.indicator_of_notMem h]
  have hw₂ (z : AdelicGroupPoints F H) (y : PlaceGroupPoints F H (.inr p₂)) :
      B.indicator (1 : AdelicGroupPoints F H → ℝ≥0∞) (z * finitePlacePointInclusion F H p₂ y) =
        B.indicator 1 z := by
    by_cases h : z ∈ B
    · rw [Set.indicator_of_mem ((hB₂ z y).mpr h), Set.indicator_of_mem h]
      rfl
    · rw [Set.indicator_of_notMem (fun h' => h ((hB₂ z y).mp h')), Set.indicator_of_notMem h]
  have hpt (x : (X₁ × X₂) × normOneAwayTwoFinitePlaces F H p₁ p₂) :
      canonicalNormOneLintegralAverage F H hH (Box.indicator 1)
          (chartedNormOneDecomposition q hne c₁ c₂ x) =
        V₁.indicator 1 x.1.1 * V₂.indicator 1 x.1.2 *
          canonicalNormOneLintegralAverage F H hH (B.indicator 1) x.2.val := by
    rw [hind]
    refine canonicalNormOneLintegralAverage_charted hH q hne c₁ c₂ _ _ _ hw₁ hw₂ x ?_
    refine ENNReal.mul_ne_top ?_ ?_
    · by_cases h : x.1.1 ∈ V₁ <;> simp [h]
    · by_cases h : x.1.2 ∈ V₂ <;> simp [h]
  have hW : Measurable fun j : normOneAwayTwoFinitePlaces F H p₁ p₂ =>
      canonicalNormOneLintegralAverage F H hH (B.indicator 1) j.val :=
    (measurable_canonicalNormOneLintegralAverage hH (measurable_one.indicator hB)).comp
      measurable_subtype_coe
  have hV : Measurable fun ab : X₁ × X₂ =>
      V₁.indicator (1 : X₁ → ℝ≥0∞) ab.1 * V₂.indicator (1 : X₂ → ℝ≥0∞) ab.2 :=
    ((measurable_one.indicator hV₁).comp measurable_fst).mul
      ((measurable_one.indicator hV₂).comp measurable_snd)
  change (Measure.haar : Measure (AdelicGroupPoints F H)) Box = _
  rw [← lintegral_indicator_one hBox,
    lintegral_haar_eq_canonicalNormOneLintegralAverage hH (measurable_one.indicator hBox), ← hmap,
    show (⇑(chartedNormOneDecomposition q hne c₁ c₂) :
        (X₁ × X₂) × normOneAwayTwoFinitePlaces F H p₁ p₂ → normOneSubgroup F H) =
      ⇑(chartedNormOneDecomposition q hne c₁ c₂).toHomeomorph.toMeasurableEquiv from rfl,
    lintegral_map_equiv _ (chartedNormOneDecomposition q hne c₁ c₂).toHomeomorph.toMeasurableEquiv]
  change ∫⁻ x, canonicalNormOneLintegralAverage F H hH (Box.indicator 1)
      (chartedNormOneDecomposition q hne c₁ c₂ x) ∂((m₁.prod m₂).prod μJ) = _
  simp_rw [hpt]
  rw [lintegral_prod_mul (f := fun ab : X₁ × X₂ =>
      V₁.indicator (1 : X₁ → ℝ≥0∞) ab.1 * V₂.indicator (1 : X₂ → ℝ≥0∞) ab.2)
    hV.aemeasurable hW.aemeasurable,
    lintegral_prod_mul (measurable_one.indicator hV₁).aemeasurable
      (measurable_one.indicator hV₂).aemeasurable,
    lintegral_indicator_one hV₁, lintegral_indicator_one hV₂]

end Langlands.TraceFormula
