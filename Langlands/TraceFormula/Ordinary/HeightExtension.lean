import Langlands.TraceFormula.Ordinary.HeightProfile
import Langlands.TraceFormula.Ordinary.NormalizedHaar
import Langlands.TraceFormula.Ordinary.CentralLift

/-! # Extending norm-one tests along ordinary height coordinates -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.NormalizedDiscrete

universe u

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {A : Type u} [NormedAddCommGroup A]
    [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] (b : HeightProfile A)
    (hG : IsConnectedReductive G) (e : RealCharacterDual F G ≃L[ℝ] A)

local notation "B" => ordinaryDatum hG e
local notation "N" => normOneSubgroup F G
local notation "H" => AdelicGroupPoints F G

/-- Ordinary height coordinates on the full adelic group. -/
def ordinaryDatum.coordinates : N × A ≃ₜ H where
  toFun q := q.1.val * (B).lift q.2
  invFun g := (⟨g * ((B).lift ((B).height g))⁻¹, by
    apply (ordinaryDatum.height_eq_zero_iff hG e _).mp
    have h := (B).height_mul_lift (g * ((B).lift ((B).height g))⁻¹) ((B).height g)
    rw [inv_mul_cancel_right] at h
    exact add_right_cancel (h.symm.trans (zero_add _).symm)⟩, (B).height g)
  left_inv q := by
    apply Prod.ext
    · apply Subtype.ext
      dsimp only
      rw [(B).height_mul_lift, (ordinaryDatum.height_eq_zero_iff hG e _).mpr q.1.property,
        zero_add, mul_inv_cancel_right]
    · exact ((B).height_mul_lift _ _).trans (by
        rw [(ordinaryDatum.height_eq_zero_iff hG e _).mpr q.1.property, zero_add])
  right_inv g := inv_mul_cancel_right _ _
  continuous_toFun := (continuous_subtype_val.comp continuous_fst).mul
    ((B).continuous_lift.comp continuous_snd)
  continuous_invFun := by
    have hh : Continuous (B).height := by
      simp only [show (B).height = fun g => e (characterLog F G g) from
        funext (ordinaryDatum.height hG e)]
      exact e.continuous.comp (continuous_characterLog F G)
    exact ((continuous_id.mul ((B).continuous_lift.comp hh).inv).subtype_mk _).prodMk hh

namespace HeightProfile

variable (k : C_c(normOneSubgroup F G, ℂ))

/-- Multiply a norm-one test by the profile in split coordinates. -/
def extend (g : H) : ℂ :=
  let q := (ordinaryDatum.coordinates hG e).symm g
  k q.1 * b.val q.2

theorem extend_mul_lift (n : N) (x : A) :
    b.extend hG e k (n.val * (B).lift x) = k n * b.val x := by
  change k ((ordinaryDatum.coordinates hG e).symm (ordinaryDatum.coordinates hG e (n,x))).1 *
    b.val ((ordinaryDatum.coordinates hG e).symm (ordinaryDatum.coordinates hG e (n,x))).2 = _
  rw [Homeomorph.symm_apply_apply]

theorem extend_normOne (n : N) : b.extend hG e k n.val = k n := by
  simpa only [Datum.lift_zero, mul_one, b.zero] using b.extend_mul_lift hG e k n 0

theorem extend_translate {Z : Subgroup N} (z : Z) (g : H) :
    b.extend hG e (CentralLift.translate z k) g = b.extend hG e k (z.val.val * g) := by
  obtain ⟨⟨n, x⟩, rfl⟩ := (ordinaryDatum.coordinates hG e).surjective g
  change b.extend hG e _ (n.val * (B).lift x) =
    b.extend hG e k (z.val.val * (n.val * (B).lift x))
  rw [← mul_assoc, ← Subgroup.coe_mul, extend_mul_lift, extend_mul_lift]
  rfl

theorem continuous_extend : Continuous (b.extend hG e k) :=
  (k.continuous.comp (ordinaryDatum.coordinates hG e).symm.continuous.fst).mul
    (b.val.continuous.comp (ordinaryDatum.coordinates hG e).symm.continuous.snd)

theorem compact_extend (hc : HasCompactSupport b.val) : HasCompactSupport (b.extend hG e k) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((k.hasCompactSupport.prod hc).image (ordinaryDatum.coordinates hG e).continuous)
  intro g hg
  refine ⟨(ordinaryDatum.coordinates hG e).symm g, ?_, (ordinaryDatum.coordinates hG e).apply_symm_apply g⟩
  exact ⟨subset_tsupport _ (left_ne_zero_of_mul hg), subset_tsupport _ (right_ne_zero_of_mul hg)⟩

variable [MeasurableSpace A] [BorelSpace A]

theorem integrable_extend : Integrable (b.extend hG e k) Measure.haar := by
  have hm := ordinaryDatum.measurePreserving_mul_lift hG e
  rw [← hm.map_eq, integrable_map_measure (b.continuous_extend hG e k).aestronglyMeasurable
    hm.measurable.aemeasurable]
  exact ((k.continuous.integrable_of_hasCompactSupport k.hasCompactSupport).mul_prod
    b.val.integrable).congr (Filter.Eventually.of_forall fun q =>
      (b.extend_mul_lift hG e k q.1 q.2).symm)

theorem separates_extend : b.Separates (ordinaryDatum.normOneSlice hG e) (b.extend hG e k) := by
  filter_upwards [(ordinaryDatum.normOneSlice hG e).zero] with g hg
  let n : N := ⟨g, (ordinaryDatum.height_eq_zero_iff hG e g).mp hg⟩
  intro x
  rw [ordinaryDatum.splitTest_zero, ordinaryDatum.splitTest_apply]
  exact (b.extend_mul_lift hG e k n x).trans (congrArg (· * b.val x) (b.extend_normOne hG e k n).symm)

theorem regular_extend : (ordinaryDatum.normOneSlice hG e).FourierRegular (b.extend hG e k) := by
  apply b.regular _ (b.separates_extend hG e k)
  simp only [ordinaryDatum.splitTest_zero]
  change Integrable (b.extend hG e k)
    ((ordinaryDatum.fibreHaar hG e).map (Subtype.val : N → H))
  rw [integrable_map_measure (b.continuous_extend hG e k).aestronglyMeasurable
    measurable_subtype_coe.aemeasurable]
  exact (k.continuous.integrable_of_hasCompactSupport k.hasCompactSupport).congr
    (Filter.Eventually.of_forall fun n => (b.extend_normOne hG e k n).symm)

end HeightProfile
end Langlands.TraceFormula.Ordinary
