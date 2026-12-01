import Langlands.TraceFormula.DivisionAlgebraProductTraceComparisonStatement
import Langlands.TraceFormula.NormOneThreePlaceOrbital
import Langlands.Global.AdelicOpenIwasawaCompact

/-! # Vanishing of a product orbital integral from one finite factor -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2600
set_option maxHeartbeats 3500000

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open Langlands.QuotientIntegration AdelicGroupAutomorphism

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

variable (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine G.X.left]

local notation "A" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G
local notation "Place" => Langlands.Global.FinitePlace F

private theorem infinite_finitePlacePointInclusion (p : Place)
    (x : PlaceGroupPoints F G (.inr p)) :
    AdelicGroupPoints.infinite F G (finitePlacePointInclusion F G p x) = 1 := by
  apply (InfiniteAdelicGroupPoints.completions F G).injective
  funext w
  rw [InfiniteAdelicGroupPoints.completions_apply, ← atInfinitePlace_eq_atPlace_infinite, map_one]
  change atPlace F G (.inl w) (finitePlacePointInclusion F G p x) = 1
  exact atPlace_finitePlacePointInclusion_of_ne F G p _ (by simp) x

/-- A factored test splits off any displayed finite factor. The exterior factor is
invariant under insertion at the omitted place. -/
theorem exists_finiteFactor_of_infiniteFactorization (S : Finset Place) (p : Place) (hp : p ∈ S)
    (fInf : InfiniteAdelicGroupPoints F G → ℂ)
    (φ : ∀ q : Place, PlaceGroupPoints F G (.inr q) → ℂ)
    (U : ∀ q : Place, Subgroup (PlaceGroupPoints F G (.inr q)))
    (f : A → ℂ) (hf : IsAdelicInfiniteFactorization F G S fInf φ U f) :
    ∃ w : A → ℂ, (∀ z y, w (z * finitePlacePointInclusion F G p y) = w z) ∧
      f = fun z => φ p (atPlace F G (.inr p) z) * w z := by
  classical
  let good := {z : A | ∀ q ∉ S, atPlace F G (.inr q) z ∈ U q}
  let w := good.indicator (fun z => fInf (AdelicGroupPoints.infinite F G z) *
    ∏ q ∈ S.erase p, φ q (atPlace F G (.inr q) z))
  refine ⟨w, ?_, ?_⟩
  · intro z y
    have hInt : z * finitePlacePointInclusion F G p y ∈ good ↔ z ∈ good := by
      change (∀ q ∉ S, _) ↔ (∀ q ∉ S, _)
      apply forall_congr'
      intro q
      apply imp_congr_right
      intro hq
      have hqp : q ≠ p := fun h => hq (h.symm ▸ hp)
      rw [atPlace_mul_finitePlacePointInclusion_of_ne F G hqp]
    change good.indicator _ (z * finitePlacePointInclusion F G p y) = good.indicator _ z
    by_cases hz : z ∈ good
    · rw [Set.indicator_of_mem (hInt.mpr hz), Set.indicator_of_mem hz, map_mul,
        infinite_finitePlacePointInclusion F G p y, mul_one]
      exact congrArg (fInf (AdelicGroupPoints.infinite F G z) * ·) (Finset.prod_congr rfl fun q hq =>
        congrArg (φ q) (atPlace_mul_finitePlacePointInclusion_of_ne F G (Finset.ne_of_mem_erase hq) z y))
    · rw [Set.indicator_of_notMem (hInt.not.mpr hz), Set.indicator_of_notMem hz]
  · funext z
    rw [hf z]
    change good.indicator _ z = _ * good.indicator _ z
    by_cases hz : z ∈ good
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz,
        ← Finset.mul_prod_erase S (fun q => φ q (atPlace F G (.inr q) z)) hp]
      ring
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, mul_zero]

variable [LocallyOfFiniteType G.X.hom]

local notation "Gₚ" => fun p : Place => PlaceGroupPoints F G (Sum.inr p)
local notation "Cₚ" => fun p : Place => fun δ : H =>
  twistedCentralizer (placeOne F G p) (normOneFinitePlaceProjection F G p δ)

set_option maxHeartbeats 4500000 in
/-- A finite factor with zero orbital integral forces the canonical averaged
orbital integral to vanish for every compatible quotient measure. -/
theorem canonicalOrbitalIntegral_eq_zero_of_finiteFactor
    (hG : IsConnectedReductive G) (p : Place) (δ : H)
    (hcomm : ∀ x y : twistedCentralizer (MonoidHom.id H) δ, x * y = y * x)
    (m : Measure (Gₚ p)) [m.IsHaarMeasure] (mC : Measure (Cₚ p δ))
    [mC.IsMulRightInvariant] [IsFiniteMeasureOnCompacts mC] [mC.IsOpenPosMeasure]
    [mp : MeasurableSpace (LeftQuotient (Cₚ p δ))] [bp : BorelSpace (LeftQuotient (Cₚ p δ))]
    (νp : Measure (LeftQuotient (Cₚ p δ))) (hp : IsCompatible (Cₚ p δ) m mC νp)
    (fv : Gₚ p → ℂ) (fw : A → ℂ) (hfw : ∀ z y, fw (z * finitePlacePointInclusion F G p y) = fw z)
    (hz : twistedOrbitalIntegral (placeOne F G p) (normOneFinitePlaceProjection F G p δ) νp fv = 0) :
    ∀ [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id H) δ))]
      [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id H) δ))]
      (mH : Measure (twistedCentralizer (MonoidHom.id H) δ)) [mH.IsMulRightInvariant]
      [IsFiniteMeasureOnCompacts mH] [mH.IsOpenPosMeasure]
      (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id H) δ))),
      IsCompatible (twistedCentralizer (MonoidHom.id H) δ) (Measure.haar : Measure H) mH ν →
      orbitalIntegral δ ν
        (canonicalNormOneAverage F G hG (fun z => fv (atPlace F G (.inr p) z) * fw z)) = 0 := by
  let T := canonicalTorus F G
  let i := canonicalComponent F G
  let : (characterRestrict i).range.FiniteIndex := canonical_finiteIndex F G hG
  let := AdelicGroupPoints.normOneHaarRightInvariant F G hG.smooth hG.connectedSpace
  have hs := isSplitComponent_canonicalComponent F G
  obtain ⟨I, hI, ⟨e⟩⟩ := hs.1.1.1
  let : Fintype I := Fintype.ofFinite I
  let hi := canonical_characterRestrict_injective F G centralSplitTorusCharacter hG
  let hc := hs.1.2
  have hcomm' : ∀ x y : twistedCentralizer (normOneOne F G) δ, x * y = y * x := by
    rw [normOneOne_eq_id]
    exact hcomm
  have hmp : mp = borel _ := bp.measurable_eq
  subst mp
  obtain ⟨m', ν', hcpt, hpos, hright, hν', E, hE⟩ :=
    normOneFinitePlaceOrbital_one F G T i hi I e hc p δ hcomm' m mC νp hp
  let := hcpt
  let := hpos
  let := hright
  have he := hE fv fw hfw
  rw [hz, zero_mul] at he
  let fp : A → ℂ := fun z => fv (atPlace F G (.inr p) z) * fw z
  have haverage : canonicalNormOneAverage F G hG fp =
      normOnePositiveAverage F G T i (normalizedPositiveHaarMeasure F G T i hi I e hc) fp := by
    funext x
    unfold canonicalNormOneAverage normOnePositiveAverage
    rw [intrinsicPositiveHaarMeasure_eq F G T i hi I e hc hs.1.1.1]
  unfold orbitalIntegral
  rw [haverage, ← normOneOne_eq_id F G]
  intro mQ bQ mH _ _ _ ν hν
  have hmQ : mQ = borel _ := bQ.measurable_eq
  subst mQ
  by_contra hn
  exact (twistedOrbitalIntegral_ne_zero_iff_of_isCompatible (normOneOne F G)
    (normOneAut F (1 : Aut G)).continuous δ Measure.haar hν hν' _).mp hn he

end Langlands.TraceFormula
