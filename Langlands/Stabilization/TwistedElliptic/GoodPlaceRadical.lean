import Langlands.Stabilization.TwistedElliptic.GoodPlaceReplacement
import Langlands.Analysis.Local.InvolutiveHaarCharacter

/-! # Swapping one finite coordinate on two copies of a radical -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj CompactlySupported

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity.FiniteCoordinate

open Global AdelicGroupPoints Automorphic.GroupSchemeFunctions GroupScheme

universe u

variable {F : Type u} [Field F] [NumberField F]
  {A : GroupScheme (Spec (CommRingCat.of F))} [IsAffine A.X.left] (v : FinitePlace F)

local notation "G" => AdelicGroupPoints F A

private theorem keep_map {B : GroupScheme (Spec (CommRingCat.of F))} [IsAffine B.X.left]
    (r : B ⟶ A) (x : AdelicGroupPoints F B) :
    AdelicGroupPoints.map F B A r (keep v x) = keep v (AdelicGroupPoints.map F B A r x) := by
  apply ext_atPlace F A
  intro w
  by_cases hw : w = .inr v
  · subst w
    rw [atPlace_map, at_keep, at_keep, atPlace_map]
  · rw [atPlace_map, away_keep v _ hw, map_one, away_keep v _ hw]

/-- A represented rational parabolic radical is stable under retaining a coordinate. -/
theorem keep_radical {P U : SubgroupFunctor A} (hU : IsRationalParabolicRadical P U)
    (n : AdelicSubgroupPoints.adelicPoints F A U) :
    keep v (n : G) ∈ AdelicSubgroupPoints.adelicPoints F A U := by
  obtain ⟨P₀, U₀, a, r, ha, _, hr, rfl⟩ := hU
  let : IsClosedImmersion a.hom.hom.left := ha.isClosedSubgroup
  let : IsClosedImmersion r.hom.hom.left := hr.isClosedSubgroup
  let : IsAffineHom P₀.X.hom := by
    rw [← Over.w a.hom.hom]
    infer_instance
  let : IsAffineHom U₀.X.hom := by
    rw [← Over.w r.hom.hom]
    infer_instance
  let : IsAffine U₀.X.left := isAffine_of_isAffineHom U₀.X.hom
  have hn : ∃ x : AdelicGroupPoints F U₀,
      AdelicGroupPoints.map F U₀ A (r ≫ a) x = (n : G) := n.property
  obtain ⟨x, hx⟩ := hn
  exact ⟨keep v x, (keep_map v (r ≫ a) x).trans (congrArg (keep v) hx)⟩

private theorem eq_of_parts {x y : G} (he : erase v x = erase v y)
    (hk : keep v x = keep v y) : x = y :=
  (erase_mul_keep v x).symm.trans ((congrArg₂ (· * ·) he hk).trans (erase_mul_keep v y))

set_option autoImplicit false
variable (N : Subgroup (AdelicGroupPoints F A))
variable (hN : ∀ n : N, keep v (n : (AdelicGroupPoints F A)) ∈ N)

private def combinePoints (x y : N) : N :=
  ⟨erase v (x : G) * keep v (y : G),
    N.mul_mem (N.mul_mem x.property (N.inv_mem (hN x))) (hN y)⟩

private theorem mix_def (x y : N) :
    (combinePoints v N hN x y : G) = erase v (x : G) * keep v (y : G) := rfl

private theorem mix_mix (x y : N) : combinePoints v N hN (combinePoints v N hN x y) (combinePoints v N hN y x) = x := by
  apply Subtype.ext
  simp only [mix_def, map_mul, erase_erase, erase_keep, keep_keep, keep_erase, mul_one,
    one_mul, erase_mul_keep]

private theorem mix_mul (x y z w : N) :
    combinePoints v N hN (x * z) (y * w) = combinePoints v N hN x y * combinePoints v N hN z w := by
  apply Subtype.ext
  apply eq_of_parts v
  all_goals simp only [mix_def, Subgroup.coe_mul, map_mul, erase_erase, erase_keep,
    keep_keep, keep_erase, mul_one, one_mul]

private theorem continuous_mix : Continuous (fun z : N × N => combinePoints v N hN z.1 z.2) := by
  apply Continuous.subtype_mk
  exact ((erase v).continuous.comp (continuous_subtype_val.comp continuous_fst)).mul
    ((keep v).continuous.comp (continuous_subtype_val.comp continuous_snd))

private theorem continuous_mix_rev : Continuous (fun z : N × N => combinePoints v N hN z.2 z.1) := by
  apply Continuous.subtype_mk
  exact ((erase v).continuous.comp (continuous_subtype_val.comp continuous_snd)).mul
    ((keep v).continuous.comp (continuous_subtype_val.comp continuous_fst))

/-- Exchange the two local coordinates, leaving all other coordinates unchanged. -/
def exchange : N × N ≃ₜ* N × N where
  toFun z := (combinePoints v N hN z.1 z.2, combinePoints v N hN z.2 z.1)
  invFun z := (combinePoints v N hN z.1 z.2, combinePoints v N hN z.2 z.1)
  left_inv z := Prod.ext (mix_mix v N hN z.1 z.2) (mix_mix v N hN z.2 z.1)
  right_inv z := Prod.ext (mix_mix v N hN z.1 z.2) (mix_mix v N hN z.2 z.1)
  map_mul' z w := Prod.ext (mix_mul v N hN z.1 z.2 w.1 w.2)
    (mix_mul v N hN z.2 z.1 w.2 w.1)
  continuous_toFun := (continuous_mix v N hN).prodMk (continuous_mix_rev v N hN)
  continuous_invFun := (continuous_mix v N hN).prodMk (continuous_mix_rev v N hN)

variable [LocallyOfFiniteType A.X.hom] [LocallyCompactSpace N] [SecondCountableTopology N]

theorem exchange_preserves (m : Measure N) [m.IsHaarMeasure] :
    MeasurePreserving (exchange v N hN) (m.prod m) (m.prod m) := by
  let e := exchange v N hN
  have hi : Function.Involutive e := fun z => e.left_inv z
  have hc := RankinSelberg.TwoBlockFirstBlockLaurent.mulEquivHaarChar_eq_one_of_involutive e hi
  refine ⟨e.continuous.measurable, ?_⟩
  simpa only [hc, one_smul] using mulEquivHaarChar_smul_map (m.prod m) e

local notation "p" => atPlace F A (Sum.inr v)

omit [LocallyOfFiniteType A.X.hom] [LocallyCompactSpace N] [SecondCountableTopology N] in
private theorem exchange_product (f : C_c(G, ℂ))
    (hf : ∀ g : G, f g = f (erase v g) * f (keep v g) ∧ (f (keep v g) = 0 ∨ f (keep v g) = 1))
    (b : PlaceGroupPoints F A (.inr v) → ℂ) (x y : G) (z : N × N) :
    let w := exchange v N hN z
    f (erase v (x * (w.1 : G) * y)) * b (p (x * (w.1 : G) * y)) * (‖f (w.2 : G)‖ : ℂ) =
      f (erase v x * (z.1 : G) * erase v y) *
        (b (p (x * (z.2 : G) * y)) * (‖f (erase v (z.2 : G))‖ : ℂ)) := by
  have hw₁ : ((exchange v N hN z).1 : G) = erase v (z.1 : G) * keep v (z.2 : G) := rfl
  have hw₂ : ((exchange v N hN z).2 : G) = erase v (z.2 : G) * keep v (z.1 : G) := rfl
  dsimp only
  rw [hw₁, hw₂, (hf (erase v (z.2 : G) * keep v (z.1 : G))).1,
    (hf (erase v x * (z.1 : G) * erase v y)).1]
  simp only [map_mul, erase_erase, erase_keep, keep_erase, keep_keep, at_keep, erase_at,
    one_mul, mul_one]
  rcases (hf z.1).2 with h | h <;> simp only [h, mul_zero, norm_zero, Complex.ofReal_zero,
    zero_mul, mul_one, mul_assoc]

omit [IsAffine A.X.left] [LocallyOfFiniteType A.X.hom] [LocallyCompactSpace N] [SecondCountableTopology N] in
private theorem integral_norm_ne_zero (hclosed : IsClosed (N : Set G))
    (m : Measure N) [m.IsHaarMeasure] (f : C_c(G, ℂ)) (h1 : f 1 = 1) :
    (∫ n : N, (‖f (n : G)‖ : ℂ) ∂m) ≠ 0 := by
  have hc : Continuous (fun n : N => ‖f (n : G)‖) :=
    (f.continuous.comp continuous_subtype_val).norm
  have hs : HasCompactSupport (fun n : N => ‖f (n : G)‖) :=
    (f.hasCompactSupport.comp_isClosedEmbedding hclosed.isClosedEmbedding_subtypeVal).norm
  rw [integral_complex_ofReal, Complex.ofReal_ne_zero]
  exact (integral_pos_of_integrable_nonneg_nonzero (x := 1) hc
    (hc.integrable_of_hasCompactSupport hs) (fun _ => norm_nonneg _) (by simp [h1])).ne'

include hN in
/-- On a closed subgroup stable under coordinate separation, vanishing transfers
from the original test to every replacement of the local factor. -/
theorem replacement_vanishes (hclosed : IsClosed (N : Set G)) (m : Measure N) [m.IsHaarMeasure]
    (f : C_c(G, ℂ)) (h1 : f 1 = 1)
    (hf : ∀ g : G, f g = f (erase v g) * f (keep v g) ∧ (f (keep v g) = 0 ∨ f (keep v g) = 1))
    (hvan : ∀ x y : G, ∫ n : N, f (x * (n : G) * y) ∂m = 0)
    (b : PlaceGroupPoints F A (.inr v) → ℂ) (x y : G) :
    ∫ n : N, f (erase v (x * (n : G) * y)) * b (p (x * (n : G) * y)) ∂m = 0 := by
  let a₁ := fun n : N => f (erase v (x * (n : G) * y)) * b (p (x * (n : G) * y))
  let a₂ := fun n : N => (‖f (n : G)‖ : ℂ)
  let c₁ := fun n : N => f (erase v x * (n : G) * erase v y)
  let c₂ := fun n : N => b (p (x * (n : G) * y)) * (‖f (erase v (n : G))‖ : ℂ)
  have hzero : (∫ n, c₁ n ∂m) = 0 := hvan _ _
  have hne : (∫ n, a₂ n ∂m) ≠ 0 := integral_norm_ne_zero N hclosed m f h1
  apply (mul_eq_zero.mp (show (∫ n, a₁ n ∂m) * (∫ n, a₂ n ∂m) = 0 from ?_)).resolve_right hne
  rw [← integral_prod_mul a₁ a₂, ← (exchange_preserves v N hN m).integral_comp
    (exchange v N hN).toHomeomorph.measurableEmbedding]
  calc
    _ = ∫ z : N × N, c₁ z.1 * c₂ z.2 ∂m.prod m :=
      integral_congr_ae (Filter.Eventually.of_forall (exchange_product v N hN f hf b x y))
    _ = 0 := by rw [integral_prod_mul, hzero, zero_mul]

end Langlands.Stabilization.TwistedElliptic.TraceDensity.FiniteCoordinate
