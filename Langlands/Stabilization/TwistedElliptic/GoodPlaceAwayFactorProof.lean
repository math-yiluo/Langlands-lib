import Langlands.Stabilization.TwistedElliptic.GoodPlaceRadical
import Langlands.Stabilization.TwistedElliptic.SemisimpleCuspidalKernelProof

/-! # Away factors supplied by one fixed normalized cuspidal test -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj CompactlySupported

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global AdelicGroupPoints Automorphic.GroupSchemeFunctions TraceDensity
open TraceDensity.FiniteCoordinate

universe u

/-- Delete a good coordinate and reinsert arbitrary local subgroup indicators
through any continuous local identification. -/
theorem goodPlaceAwayFactor : GoodPlaceAwayFactorStatement.{u} := by
  intro F _ _ A _ _ d a hA f h1 hf hvan
  filter_upwards [eventually_factor f h1 hf] with v hv
  intro L _ _ _ i D hD
  have := a.strip.1
  change a.IsAwayFactor D (project v i) ((ofPlaceContinuous F A (.inr v)).comp i)
    (fun g => f (erase v g))
  refine ⟨f.continuous.comp (erase v).continuous, by simp only [map_one, h1], ?_, ?_, ?_⟩
  · intro g l
    have he : erase v (((ofPlaceContinuous F A (.inr v)).comp i) l) = 1 := erase_insert v (i l)
    simp only [map_mul, he, one_mul, mul_one, and_self]
  · intro b
    exact replacement_compact v i f b b.hasCompactSupport.isCompact (subset_tsupport _)
  · intro K hK
    let b := (K : Set L).indicator (fun _ => (1 : ℂ))
    have ht := replacement_test v i f hf K hK
    let g : C_c(AdelicGroupPoints F A, ℂ) :=
      ⟨⟨fun z => f (erase v z) * b (project v i z), ht.1.1⟩, ht.2.1⟩
    refine semisimpleCuspidalKernel hA (a.m.map Subtype.val) D hD g ht ?_
    intro P x y
    have r : ParabolicDynamicStatement.{u} := parabolicDynamic
    have hG := hA.isConnectedReductive
    let N := AdelicSubgroupPoints.adelicPoints F A (properRationalParabolicRadicals r hG P)
    let m := properParabolicHaarMeasure F A r hG P
    have hm : m.IsHaarMeasure := Measure.IsHaarMeasure.smul _
      (AdelicSubgroupPoints.quotientMassNormalizer_ne_zero F A _)
      (AdelicSubgroupPoints.quotientMassNormalizer_ne_top F A _)
    exact replacement_vanishes v N (keep_radical v (rationalParabolicRadical_spec r hG P.val))
      (isClosed_properRationalParabolicRadicalAdelicPoints F A r hG P) m f h1 hv (hvan P)
      (fun l => b (i.symm l)) x y

end Langlands.Stabilization.TwistedElliptic
