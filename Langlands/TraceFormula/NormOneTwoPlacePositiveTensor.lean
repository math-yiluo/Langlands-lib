import Langlands.TraceFormula.NormOneTwoFinitePlaceSplit
import Langlands.TraceFormula.ProductOrbitVanishing

/-! # The canonical average of a tensor with two finite local factors

In the product coordinates of the norm-one adelic group given by two finite places, the
canonical average over the positive central subgroup of a function with two local factors is
the product of the two local factors and the average of the exterior factor.
-/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2600
set_option maxHeartbeats 3000000

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme

variable (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (p₁ p₂ : Langlands.Global.FinitePlace F)

/-- The canonical average of `z ↦ f₁(z_{p₁}) f₂(z_{p₂}) fw(z)`, with `fw` invariant under the
points at `p₁` and `p₂`, is `f₁ ⊗ f₂` times the canonical average of `fw` in the two-place
product coordinates of the norm-one group. -/
theorem canonicalNormOneAverage_twoFinitePlace (hG : IsConnectedReductive G)
    (q : CanonicalNormOneProjection F G) (hne : p₁ ≠ p₂)
    (f₁ : PlaceGroupPoints F G (.inr p₁) → ℂ) (f₂ : PlaceGroupPoints F G (.inr p₂) → ℂ)
    (fw : AdelicGroupPoints F G → ℂ)
    (h₁ : ∀ z y, fw (z * finitePlacePointInclusion F G p₁ y) = fw z)
    (h₂ : ∀ z y, fw (z * finitePlacePointInclusion F G p₂ y) = fw z)
    (x : (PlaceGroupPoints F G (.inr p₁) × PlaceGroupPoints F G (.inr p₂)) ×
      normOneAwayTwoFinitePlaces F G p₁ p₂) :
    canonicalNormOneAverage F G hG
        (fun z => f₁ (atPlace F G (.inr p₁) z) * f₂ (atPlace F G (.inr p₂) z) * fw z)
        (normOneTwoFinitePlaceDecomposition F G p₁ p₂ q hne x) =
      f₁ x.1.1 * f₂ x.1.2 * canonicalNormOneAverage F G hG fw x.2.val := by
  let T := canonicalTorus F G
  let i := canonicalComponent F G
  let : (characterRestrict i).range.FiniteIndex := canonical_finiteIndex F G hG
  have hs := isSplitComponent_canonicalComponent F G
  obtain ⟨I, hI, ⟨e⟩⟩ := hs.1.1.1
  let : Fintype I := Fintype.ofFinite I
  let hi := canonical_characterRestrict_injective F G centralSplitTorusCharacter hG
  let hc := hs.1.2
  let ρ := normalizedPositiveHaarMeasure F G T i hi I e hc
  have havg (g : AdelicGroupPoints F G → ℂ) :
      canonicalNormOneAverage F G hG g = normOnePositiveAverage F G T i ρ g := by
    funext y
    unfold canonicalNormOneAverage normOnePositiveAverage
    rw [intrinsicPositiveHaarMeasure_eq F G T i hi I e hc hs.1.1.1]
  rw [havg, havg]
  let P := positivePointMap F G T i
  let D := normOneTwoFinitePlaceDecomposition F G p₁ p₂ q hne
  let d : AdelicGroupPoints F G := twoFinitePlaceInclusion F G p₁ p₂ hne x.1
  let z : AdelicGroupPoints F G := x.2.val.val
  have hker : (q.proj d : AdelicGroupPoints F G) * d⁻¹ ∈ canonicalSubgroup F G := by
    rw [← q.ker_eq]
    change q.proj ((q.proj d : AdelicGroupPoints F G) * d⁻¹) = 1
    rw [map_mul, map_inv, q.fixes, mul_inv_cancel]
  rw [canonicalSubgroup_eq_imageSubgroup F G] at hker
  obtain ⟨b, hb, hPb⟩ := hker
  let b' : intrinsicSubgroup F T := ⟨b, hb⟩
  have hPb' : P b' = (q.proj d : AdelicGroupPoints F G) * d⁻¹ := hPb
  have hD : ((D x : normOneSubgroup F G) : AdelicGroupPoints F G) = P b' * d * z := by
    change (q.proj d : AdelicGroupPoints F G) * z = _
    rw [hPb', inv_mul_cancel_right]
  have hcomm : d * z = z * d :=
    twoFinitePlaceInclusion_commute F G p₁ p₂ hne x.1 (normOneAwayInclusion F G p₁ p₂ x.2)
  have htransport (a : intrinsicSubgroup F T) :
      P a * (D x : AdelicGroupPoints F G) = P (a * b') * z * d := by
    rw [hD, map_mul]
    simp only [mul_assoc, hcomm]
  have hfw (y : AdelicGroupPoints F G)
      (l : PlaceGroupPoints F G (.inr p₁) × PlaceGroupPoints F G (.inr p₂)) :
      fw (y * twoFinitePlaceInclusion F G p₁ p₂ hne l) = fw y := by
    change fw (y * (finitePlacePointInclusion F G p₁ l.1 *
      finitePlacePointInclusion F G p₂ l.2)) = fw y
    rw [← mul_assoc, h₂, h₁]
  have hT : IsSplitTorus T.toGrp := ⟨I, inferInstance, ⟨e⟩⟩
  have hsymm : normOneTwoFinitePlaceProjection F G p₁ p₂ (D x) = x.1 :=
    congrArg Prod.fst (D.symm_apply_apply x)
  have hq₁ (a : intrinsicSubgroup F T) :
      atPlace F G (.inr p₁) (P a * (D x : AdelicGroupPoints F G)) = x.1.1 := by
    change atPlace F G (.inr p₁) (positivePointMap F G T i a * (D x : AdelicGroupPoints F G)) = _
    rw [atPlace_positivePointMap_mul F G T i hT p₁]
    exact congrArg Prod.fst hsymm
  have hq₂ (a : intrinsicSubgroup F T) :
      atPlace F G (.inr p₂) (P a * (D x : AdelicGroupPoints F G)) = x.1.2 := by
    change atPlace F G (.inr p₂) (positivePointMap F G T i a * (D x : AdelicGroupPoints F G)) = _
    rw [atPlace_positivePointMap_mul F G T i hT p₂]
    exact congrArg Prod.snd hsymm
  let := positiveIsTopologicalGroup F T I e
  let := normalizedPositiveHaarMeasure_isMulRightInvariant F G T i hi I e hc
  unfold normOnePositiveAverage
  calc
    _ = ∫ a, f₁ x.1.1 * f₂ x.1.2 * fw (P (a * b') * z) ∂ρ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun a => by
        change f₁ (atPlace F G (.inr p₁) (P a * (D x : AdelicGroupPoints F G))) *
          f₂ (atPlace F G (.inr p₂) (P a * (D x : AdelicGroupPoints F G))) *
          fw (P a * (D x : AdelicGroupPoints F G)) = _
        rw [hq₁ a, hq₂ a, htransport a, hfw])
    _ = _ := by
      rw [integral_const_mul]
      have hright := integral_mul_right_eq_self («μ» := ρ) (fun a => fw (P a * z)) b'
      exact congrArg (fun t => f₁ x.1.1 * f₂ x.1.2 * t) hright

end Langlands.TraceFormula
