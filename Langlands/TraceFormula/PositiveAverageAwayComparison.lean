import Langlands.TraceFormula.NormOneAwayComparison
import Langlands.TraceFormula.NormOneTwoPlacePositiveTensor

/-!
# Canonical positive averages under an isomorphism of away groups

Let `H` and `G` be connected reductive groups over a number field whose adelic groups away
from two finite places are identified by an isomorphism that matches the canonical positive
central subgroups. The canonical averages of corresponding functions then agree up to one
positive constant, which depends only on the isomorphism.
-/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2600
set_option maxHeartbeats 3000000

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open scoped CategoryTheory.MonObj NNReal ENNReal

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open Langlands.QuotientIntegration

section Explicit

variable (F : Type) [Field F] [NumberField F]
  (H G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (p₁ p₂ : Langlands.Global.FinitePlace F)
  (TH : CommGroupScheme (Spec (CommRingCat.of F))) (iH : TH.toGrp ⟶ H)
  (hiH : Function.Injective (characterRestrict iH)) [(characterRestrict iH).range.FiniteIndex]
  (IH : Type) [Fintype IH] (eH : TH.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) IH)
  (hcH : IsCentral iH)
  (TG : CommGroupScheme (Spec (CommRingCat.of F))) (iG : TG.toGrp ⟶ G)
  (hiG : Function.Injective (characterRestrict iG)) [(characterRestrict iG).range.FiniteIndex]
  (IG : Type) [Fintype IG] (eG : TG.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) IG)
  (hcG : IsCentral iG)
  (e : awayTwoFinitePlaces F H p₁ p₂ ≃ₜ* awayTwoFinitePlaces F G p₁ p₂)

/-- For split central tori whose positive points lie in the away groups and correspond under
the isomorphism `e`, the positive averages of corresponding functions agree up to a positive
constant, after removing the positive factor of the image point. -/
theorem exists_positiveAverage_awayScale
    (hPH : ∀ t, positivePointMap F H TH iH t ∈ awayTwoFinitePlaces F H p₁ p₂)
    (hPG : ∀ u, positivePointMap F G TG iG u ∈ awayTwoFinitePlaces F G p₁ p₂)
    (himg : ∀ t, ∃ u, positivePointMap F G TG iG u = (e ⟨positivePointMap F H TH iH t, hPH t⟩).val)
    (himg' : ∀ u, ∃ t,
      positivePointMap F H TH iH t = (e.symm ⟨positivePointMap F G TG iG u, hPG u⟩).val) :
    ∃ c : ℝ≥0, c ≠ 0 ∧
      (∀ (hwH : AdelicGroupPoints F H → ℝ≥0∞) (hwG : AdelicGroupPoints F G → ℝ≥0∞),
        (∀ y : awayTwoFinitePlaces F H p₁ p₂, hwH y.val = hwG (e y).val) →
        ∀ y : awayTwoFinitePlaces F H p₁ p₂,
          (∫⁻ t, hwH (positivePointMap F H TH iH t * y.val)
              ∂normalizedPositiveHaarMeasure F H TH iH hiH IH eH hcH) =
            (c : ℝ≥0∞) * ∫⁻ u, hwG (positivePointMap F G TG iG u *
                (normOneFactor F G TG iG hiG IG eG (e y).val : AdelicGroupPoints F G))
              ∂normalizedPositiveHaarMeasure F G TG iG hiG IG eG hcG) ∧
      ∀ (fwH : AdelicGroupPoints F H → ℂ) (fwG : AdelicGroupPoints F G → ℂ),
        (∀ y : awayTwoFinitePlaces F H p₁ p₂, fwH y.val = fwG (e y).val) →
        ∀ y : awayTwoFinitePlaces F H p₁ p₂,
          (∫ t, fwH (positivePointMap F H TH iH t * y.val)
              ∂normalizedPositiveHaarMeasure F H TH iH hiH IH eH hcH) =
            ((c : ℝ) : ℂ) * ∫ u, fwG (positivePointMap F G TG iG u *
                (normOneFactor F G TG iG hiG IG eG (e y).val : AdelicGroupPoints F G))
              ∂normalizedPositiveHaarMeasure F G TG iG hiG IG eG hcG := by
  let PH := positivePointMap F H TH iH
  let PG := positivePointMap F G TG iG
  let fH := positiveFactor F H TH iH hiH IH eH
  let fG := positiveFactor F G TG iG hiG IG eG
  let f : intrinsicSubgroup F TH → intrinsicSubgroup F TG := fun t => fG (e ⟨PH t, hPH t⟩).val
  let g : intrinsicSubgroup F TG → intrinsicSubgroup F TH := fun u => fH (e.symm ⟨PG u, hPG u⟩).val
  have hf (t : intrinsicSubgroup F TH) : PG (f t) = (e ⟨PH t, hPH t⟩).val := by
    obtain ⟨u, hu⟩ := himg t
    change PG (fG (e ⟨PH t, hPH t⟩).val) = _
    rw [← hu]
    exact congrArg PG (positiveFactor_positivePointMap F G TG iG hiG IG eG u)
  have hg (u : intrinsicSubgroup F TG) : PH (g u) = (e.symm ⟨PG u, hPG u⟩).val := by
    obtain ⟨t, ht⟩ := himg' u
    change PH (fH (e.symm ⟨PG u, hPG u⟩).val) = _
    rw [← ht]
    exact congrArg PH (positiveFactor_positivePointMap F H TH iH hiH IH eH t)
  have hinjH : Function.Injective PH := fun a b h => by
    have h' := congrArg fH h
    rwa [positiveFactor_positivePointMap, positiveFactor_positivePointMap] at h'
  have hinjG : Function.Injective PG := fun a b h => by
    have h' := congrArg fG h
    rwa [positiveFactor_positivePointMap, positiveFactor_positivePointMap] at h'
  let τ : intrinsicSubgroup F TH ≃ₜ* intrinsicSubgroup F TG :=
    { toFun := f
      invFun := g
      left_inv := fun t => hinjH (by
        rw [hg]
        have h : (⟨PG (f t), hPG (f t)⟩ : awayTwoFinitePlaces F G p₁ p₂) = e ⟨PH t, hPH t⟩ :=
          Subtype.ext (hf t)
        rw [h, e.symm_apply_apply])
      right_inv := fun u => hinjG (by
        rw [hf]
        have h : (⟨PH (g u), hPH (g u)⟩ : awayTwoFinitePlaces F H p₁ p₂) =
            e.symm ⟨PG u, hPG u⟩ := Subtype.ext (hg u)
        rw [h, e.apply_symm_apply])
      map_mul' := fun a b => by
        have h : (⟨PH (a * b), hPH (a * b)⟩ : awayTwoFinitePlaces F H p₁ p₂) =
            ⟨PH a, hPH a⟩ * ⟨PH b, hPH b⟩ := Subtype.ext (map_mul PH a b)
        change fG (e ⟨PH (a * b), hPH (a * b)⟩).val = fG (e ⟨PH a, hPH a⟩).val * fG (e ⟨PH b, hPH b⟩).val
        rw [h]
        have h' : (e (⟨PH a, hPH a⟩ * ⟨PH b, hPH b⟩)).val =
            (e ⟨PH a, hPH a⟩).val * (e ⟨PH b, hPH b⟩).val :=
          congrArg Subtype.val (e.toMulEquiv.map_mul ⟨PH a, hPH a⟩ ⟨PH b, hPH b⟩)
        rw [h']
        exact map_mul fG _ _
      continuous_toFun := fG.continuous.comp (continuous_subtype_val.comp
        (e.continuous.comp (PH.continuous.subtype_mk _)))
      continuous_invFun := fH.continuous.comp (continuous_subtype_val.comp
        (e.symm.continuous.comp (PG.continuous.subtype_mk _))) }
  let := positiveIsTopologicalGroup F TH IH eH
  let := positiveIsTopologicalGroup F TG IG eG
  let := positiveLocallyCompactSpace F TG IG eG
  let := positiveSecondCountableTopology F TG IG eG
  let ρH := normalizedPositiveHaarMeasure F H TH iH hiH IH eH hcH
  let ρG := normalizedPositiveHaarMeasure F G TG iG hiG IG eG hcG
  let := normalizedPositiveHaarMeasure_isHaarMeasure F H TH iH hiH IH eH hcH
  let := normalizedPositiveHaarMeasure_isHaarMeasure F G TG iG hiG IG eG hcG
  let := normalizedPositiveHaarMeasure_isMulRightInvariant F H TH iH hiH IH eH hcH
  let := normalizedPositiveHaarMeasure_isMulRightInvariant F G TG iG hiG IG eG hcG
  have : (Measure.map τ ρH).IsHaarMeasure := τ.isHaarMeasure_map ρH
  have : (Measure.map τ ρH).IsMulRightInvariant := isMulRightInvariant_map τ ρH
  obtain ⟨c, hc0, hc⟩ := exists_eq_smul_of_isMulRightInvariant ρG (Measure.map τ ρH)
  refine ⟨c, hc0, ?_, ?_⟩
  · intro hwH hwG hfw y
    let s := fG (e y).val
    let b : AdelicGroupPoints F G :=
      (normOneFactor F G TG iG hiG IG eG (e y).val : AdelicGroupPoints F G)
    have hsb : PG s * b = (e y).val :=
      positivePointMap_mul_normOneFactor F G TG iG hiG IG eG (e y).val
    let k : intrinsicSubgroup F TG → ℝ≥0∞ := fun u => hwG (PG (u * s) * b)
    have hpoint (t : intrinsicSubgroup F TH) : hwH (PH t * y.val) = k (τ t) := by
      have h := hfw (⟨PH t, hPH t⟩ * y)
      change hwH (PH t * y.val) = hwG (e (⟨PH t, hPH t⟩ * y)).val at h
      rw [h, map_mul]
      change hwG ((e ⟨PH t, hPH t⟩).val * (e y).val) = hwG (PG (f t * s) * b)
      rw [← hf t, ← hsb, map_mul, mul_assoc]
    calc (∫⁻ t, hwH (PH t * y.val) ∂ρH) = ∫⁻ t, k (τ t) ∂ρH :=
          lintegral_congr fun t => hpoint t
      _ = ∫⁻ u, k u ∂(Measure.map τ ρH) :=
          (lintegral_map_equiv k τ.toHomeomorph.toMeasurableEquiv).symm
      _ = ∫⁻ u, k u ∂(c • ρG) := by rw [hc]
      _ = (c : ℝ≥0∞) * ∫⁻ u, k u ∂ρG := by
          rw [lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
      _ = (c : ℝ≥0∞) * ∫⁻ u, hwG (PG u * b) ∂ρG :=
          congrArg (fun z => (c : ℝ≥0∞) * z)
            (lintegral_mul_right_eq_self («μ» := ρG) (fun u => hwG (PG u * b)) s)
  intro fwH fwG hfw y
  let s := fG (e y).val
  let b : AdelicGroupPoints F G := (normOneFactor F G TG iG hiG IG eG (e y).val : AdelicGroupPoints F G)
  have hsb : PG s * b = (e y).val := positivePointMap_mul_normOneFactor F G TG iG hiG IG eG (e y).val
  let k : intrinsicSubgroup F TG → ℂ := fun u => fwG (PG (u * s) * b)
  have hpoint (t : intrinsicSubgroup F TH) : fwH (PH t * y.val) = k (τ t) := by
    have h := hfw (⟨PH t, hPH t⟩ * y)
    change fwH (PH t * y.val) = fwG (e (⟨PH t, hPH t⟩ * y)).val at h
    rw [h, map_mul]
    change fwG ((e ⟨PH t, hPH t⟩).val * (e y).val) = fwG (PG (f t * s) * b)
    rw [← hf t, ← hsb, map_mul, mul_assoc]
  calc (∫ t, fwH (PH t * y.val) ∂ρH) = ∫ t, k (τ t) ∂ρH :=
        integral_congr_ae (Filter.Eventually.of_forall hpoint)
    _ = ∫ u, k u ∂(Measure.map τ ρH) :=
        (integral_map_equiv τ.toHomeomorph.toMeasurableEquiv k).symm
    _ = ∫ u, k u ∂(c • ρG) := by rw [hc]
    _ = (c : ℝ) • ∫ u, k u ∂ρG := integral_smul_nnreal_measure _ _
    _ = ((c : ℝ) : ℂ) * ∫ u, fwG (PG u * b) ∂ρG := by
        rw [Complex.real_smul]
        exact congrArg (fun z => ((c : ℝ) : ℂ) * z)
          (integral_mul_right_eq_self («μ» := ρG) (fun u => fwG (PG u * b)) s)

end Explicit

/-- The canonical average of a function with values in `[0, ∞]`: the lower Lebesgue integral
over the canonical positive central subgroup, for the measure `intrinsicPositiveHaarMeasure` of
`canonicalNormOneAverage`. -/
def canonicalNormOneLintegralAverage (F : Type) [Field F] [NumberField F]
    (H : GroupScheme (Spec (CommRingCat.of F))) [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
    (hH : IsConnectedReductive H) (h : AdelicGroupPoints F H → ℝ≥0∞) :
    normOneSubgroup F H → ℝ≥0∞ :=
  haveI := canonical_finiteIndex F H hH
  fun x => ∫⁻ a, h (positivePointMap F H (canonicalTorus F H) (canonicalComponent F H) a *
      (x : AdelicGroupPoints F H))
    ∂intrinsicPositiveHaarMeasure F H (canonicalTorus F H) (canonicalComponent F H)
      (canonical_characterRestrict_injective F H centralSplitTorusCharacter hH)
      (isSplitComponent_canonicalComponent F H).1.2
      (isSplitComponent_canonicalComponent F H).1.1.1

section Canonical

variable {F : Type} [Field F] [NumberField F]
  {H G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {p₁ p₂ : Langlands.Global.FinitePlace F}

/-- For connected reductive `H` and `G` and an isomorphism of away groups matching the
canonical positive subgroups, the canonical averages of corresponding functions agree up to
one positive constant under the induced isomorphism of norm-one away groups. -/
theorem exists_canonicalAverage_awayScale
    (hH : IsConnectedReductive H) (hG : IsConnectedReductive G)
    (e : awayTwoFinitePlaces F H p₁ p₂ ≃ₜ* awayTwoFinitePlaces F G p₁ p₂)
    (he : ∀ x : awayTwoFinitePlaces F H p₁ p₂,
      (e x).val ∈ canonicalSubgroup F G ↔ x.val ∈ canonicalSubgroup F H)
    (hleH : canonicalSubgroup F H ≤ awayTwoFinitePlaces F H p₁ p₂)
    (hleG : canonicalSubgroup F G ≤ awayTwoFinitePlaces F G p₁ p₂)
    (qH : CanonicalNormOneProjection F H) (qG : CanonicalNormOneProjection F G) :
    ∃ c : ℝ≥0, c ≠ 0 ∧
      (∀ (hwH : AdelicGroupPoints F H → ℝ≥0∞) (hwG : AdelicGroupPoints F G → ℝ≥0∞),
        (∀ y : awayTwoFinitePlaces F H p₁ p₂, hwH y.val = hwG (e y).val) →
        ∀ a : normOneAwayTwoFinitePlaces F H p₁ p₂,
          canonicalNormOneLintegralAverage F H hH hwH a.val =
            (c : ℝ≥0∞) * canonicalNormOneLintegralAverage F G hG hwG
              (normOneAwayEquivOfCanonical e he qH qG a).val) ∧
      ∀ (fwH : AdelicGroupPoints F H → ℂ) (fwG : AdelicGroupPoints F G → ℂ),
        (∀ y : awayTwoFinitePlaces F H p₁ p₂, fwH y.val = fwG (e y).val) →
        ∀ a : normOneAwayTwoFinitePlaces F H p₁ p₂,
          canonicalNormOneAverage F H hH fwH a.val =
            ((c : ℝ) : ℂ) * canonicalNormOneAverage F G hG fwG
              (normOneAwayEquivOfCanonical e he qH qG a).val := by
  let TH := canonicalTorus F H
  let iH := canonicalComponent F H
  let : (characterRestrict iH).range.FiniteIndex := canonical_finiteIndex F H hH
  have hsH := isSplitComponent_canonicalComponent F H
  obtain ⟨IH, hIH, ⟨eH⟩⟩ := hsH.1.1.1
  let : Fintype IH := Fintype.ofFinite IH
  let hiH := canonical_characterRestrict_injective F H centralSplitTorusCharacter hH
  let hcH := hsH.1.2
  let TG := canonicalTorus F G
  let iG := canonicalComponent F G
  let : (characterRestrict iG).range.FiniteIndex := canonical_finiteIndex F G hG
  have hsG := isSplitComponent_canonicalComponent F G
  obtain ⟨IG, hIG, ⟨eG⟩⟩ := hsG.1.1.1
  let : Fintype IG := Fintype.ofFinite IG
  let hiG := canonical_characterRestrict_injective F G centralSplitTorusCharacter hG
  let hcG := hsG.1.2
  let PH := positivePointMap F H TH iH
  let PG := positivePointMap F G TG iG
  have hmemH (t : intrinsicSubgroup F TH) : PH t ∈ canonicalSubgroup F H := by
    rw [canonicalSubgroup_eq_imageSubgroup F H]
    exact ⟨t.val, t.property, rfl⟩
  have hmemG (u : intrinsicSubgroup F TG) : PG u ∈ canonicalSubgroup F G := by
    rw [canonicalSubgroup_eq_imageSubgroup F G]
    exact ⟨u.val, u.property, rfl⟩
  have hexH (x : AdelicGroupPoints F H) (hx : x ∈ canonicalSubgroup F H) : ∃ t, PH t = x := by
    rw [canonicalSubgroup_eq_imageSubgroup F H] at hx
    obtain ⟨b, hb, hPb⟩ := hx
    exact ⟨⟨b, hb⟩, hPb⟩
  have hexG (x : AdelicGroupPoints F G) (hx : x ∈ canonicalSubgroup F G) : ∃ u, PG u = x := by
    rw [canonicalSubgroup_eq_imageSubgroup F G] at hx
    obtain ⟨b, hb, hPb⟩ := hx
    exact ⟨⟨b, hb⟩, hPb⟩
  have hPH (t : intrinsicSubgroup F TH) : PH t ∈ awayTwoFinitePlaces F H p₁ p₂ := hleH (hmemH t)
  have hPG (u : intrinsicSubgroup F TG) : PG u ∈ awayTwoFinitePlaces F G p₁ p₂ := hleG (hmemG u)
  have himg (t : intrinsicSubgroup F TH) : ∃ u, PG u = (e ⟨PH t, hPH t⟩).val :=
    hexG _ ((he ⟨PH t, hPH t⟩).mpr (hmemH t))
  have himg' (u : intrinsicSubgroup F TG) : ∃ t, PH t = (e.symm ⟨PG u, hPG u⟩).val := by
    apply hexH
    apply (he (e.symm ⟨PG u, hPG u⟩)).mp
    rw [e.apply_symm_apply]
    exact hmemG u
  obtain ⟨c, hc0, hlc, hc⟩ := exists_positiveAverage_awayScale F H G p₁ p₂ TH iH hiH IH eH hcH
    TG iG hiG IG eG hcG e hPH hPG himg himg'
  have hproj (a : normOneAwayTwoFinitePlaces F H p₁ p₂) :
      (normOneAwayEquivOfCanonical e he qH qG a).val =
        normOneFactor F G TG iG hiG IG eG (e (normOneAwayInclusion F H p₁ p₂ a)).val := by
    let y := normOneAwayInclusion F H p₁ p₂ a
    have hx := positivePointMap_mul_normOneFactor F G TG iG hiG IG eG (e y).val
    have hker : qG.proj (PG (positiveFactor F G TG iG hiG IG eG (e y).val)) = 1 := by
      have hm := hmemG (positiveFactor F G TG iG hiG IG eG (e y).val)
      rw [← qG.ker_eq] at hm
      exact hm
    change qG.proj (e y).val = _
    conv_lhs => rw [← hx]
    rw [map_mul, hker, one_mul, qG.fixes]
  refine ⟨c, hc0, ?_, ?_⟩
  · intro hwH hwG hfw a
    have havgH : canonicalNormOneLintegralAverage F H hH hwH a.val =
        ∫⁻ t, hwH (PH t * a.val.val) ∂normalizedPositiveHaarMeasure F H TH iH hiH IH eH hcH := by
      unfold canonicalNormOneLintegralAverage
      rw [intrinsicPositiveHaarMeasure_eq F H TH iH hiH IH eH hcH hsH.1.1.1]
    have havgG (x : normOneSubgroup F G) : canonicalNormOneLintegralAverage F G hG hwG x =
        ∫⁻ u, hwG (PG u * x.val) ∂normalizedPositiveHaarMeasure F G TG iG hiG IG eG hcG := by
      unfold canonicalNormOneLintegralAverage
      rw [intrinsicPositiveHaarMeasure_eq F G TG iG hiG IG eG hcG hsG.1.1.1]
    rw [havgH, havgG, hproj]
    exact hlc hwH hwG hfw (normOneAwayInclusion F H p₁ p₂ a)
  intro fwH fwG hfw a
  have havgH : canonicalNormOneAverage F H hH fwH a.val =
      ∫ t, fwH (PH t * a.val.val) ∂normalizedPositiveHaarMeasure F H TH iH hiH IH eH hcH := by
    unfold canonicalNormOneAverage
    rw [intrinsicPositiveHaarMeasure_eq F H TH iH hiH IH eH hcH hsH.1.1.1]
  have havgG (x : normOneSubgroup F G) : canonicalNormOneAverage F G hG fwG x =
      ∫ u, fwG (PG u * x.val) ∂normalizedPositiveHaarMeasure F G TG iG hiG IG eG hcG := by
    unfold canonicalNormOneAverage
    rw [intrinsicPositiveHaarMeasure_eq F G TG iG hiG IG eG hcG hsG.1.1.1]
  rw [havgH, havgG, hproj]
  exact hc fwH fwG hfw (normOneAwayInclusion F H p₁ p₂ a)

end Canonical

end Langlands.TraceFormula
