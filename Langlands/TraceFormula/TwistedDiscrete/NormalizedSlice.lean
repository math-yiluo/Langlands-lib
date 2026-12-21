import Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
import Langlands.TraceFormula.TwistedDiscrete.HeightDisintegration
import Langlands.Global.AdelicPrincipalQuotientProduct
import Langlands.Global.AdelicSplitCentreUnitaryCharacter

/-! # The adelic test in fixed-height coordinates -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj RealInnerProductSpace FourierTransform
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.TraceFormula.L2Factorization

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open ProperLevi

universe u v w

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d : ℕ}
  {hsmooth : SmoothOfRelativeDimension d G.X.hom}

local notation "H" => AdelicGroupPoints F G
local notation "D" => RealCharacterDual F G
local notation "L2" => Lp ℂ 2 (canonicalMeasure F G)
local notation "μ" => (Measure.haar : Measure H)
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
variable {hG : IsConnectedReductive G} {A : Type u} [NormedAddCommGroup A]
  [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
variable (B : Datum hG A)

/-- The positive split central point with the prescribed fixed logarithm. -/
def Datum.lift (x : A) : H :=
  ((positiveCentreLogEquiv F G hG).symm (Multiplicative.ofAdd (B.embed x))).val

theorem Datum.lift_mem (x : A) : B.lift x ∈ canonicalSubgroup F G :=
  ((positiveCentreLogEquiv F G hG).symm (Multiplicative.ofAdd (B.embed x))).property

theorem Datum.log_lift (x : A) : characterLog F G (B.lift x) = B.embed x := by
  let e := positiveCentreLogEquiv F G hG
  let y := Multiplicative.ofAdd (B.embed x)
  change characterLogHom F G (e.symm y).val = y
  rw [← positiveCentreLogEquiv_apply]
  exact e.apply_symm_apply y

@[simp] theorem Datum.lift_zero : B.lift 0 = 1 := by
  unfold lift
  rw [map_zero, ofAdd_zero, map_one]
  rfl

theorem Datum.continuous_lift : Continuous B.lift := by
  have hb : Continuous (fun x => Multiplicative.ofAdd (B.embed x)) :=
    B.embed.continuous_of_finiteDimensional
  exact continuous_subtype_val.comp ((positiveCentreLogEquiv F G hG).symm.continuous.comp hb)

theorem Datum.height_mul_lift (g : H) (x : A) :
    B.height (g * B.lift x) = B.height g + x := by
  rw [height, height, characterLog_mul, log_lift, ← add_assoc, map_add, B.project_embed]

/-- Split off the projected logarithm, before translation by the twisted origin. -/
def Datum.split : HeightSplit H (Multiplicative A) where
  h :=
    { toFun := fun g => Multiplicative.ofAdd (B.project (characterLog F G g))
      map_one' := by rw [characterLog_one, map_zero, ofAdd_zero]
      map_mul' := by intro g h; rw [characterLog_mul, map_add, ofAdd_add]
      continuous_toFun := B.project.continuous.comp (continuous_characterLog F G) }
  z :=
    { toFun := fun x => B.lift x.toAdd
      map_one' := B.lift_zero
      map_mul' := by
        intro x y
        simp only [toAdd_mul, lift, map_add, ofAdd_add, map_mul,
          Subgroup.coe_mul]
      continuous_toFun := B.continuous_lift }
  section_h x := by
    change Multiplicative.ofAdd (B.project (characterLog F G (B.lift x.toAdd))) = x
    rw [B.log_lift, B.project_embed]
    rfl
  central x g := (Subgroup.mem_center_iff.mp (canonicalSubgroup_le_center F G
    (B.lift_mem x.toAdd)) g).symm

/-- The automorphism fixes the lifted heights if it preserves the positive centre. -/
theorem Datum.theta_lift (hθ : ∀ g ∈ canonicalSubgroup F G, B.θ g ∈ canonicalSubgroup F G)
    (x : A) : B.θ (B.lift x) = B.lift x := by
  have hx : B.embed x ∈ LinearMap.ker (1 - B.θa) := B.range_embed ▸
    (LinearMap.mem_range_self B.embed x)
  have he : B.θa (B.embed x) = B.embed x := (sub_eq_zero.mp (LinearMap.mem_ker.mp hx)).symm
  have hlog : characterLog F G (B.θ (B.lift x)) = characterLog F G (B.lift x) := by
    rw [B.log_θ, B.log_lift, he]
  have eq : (⟨_, hθ _ (B.lift_mem x)⟩ : canonicalSubgroup F G) = ⟨_, B.lift_mem x⟩ := by
    apply (positiveCentreLogEquiv F G hG).injective
    rw [positiveCentreLogEquiv_apply, positiveCentreLogEquiv_apply]
    exact congrArg Multiplicative.ofAdd hlog
  exact congrArg Subtype.val eq

/-- The central twist and the canonical quotient action are both trivial on
lifted fixed heights. -/
theorem Datum.action_lift (hθ : ∀ g ∈ canonicalSubgroup F G, B.θ g ∈ canonicalSubgroup F G)
    (x : A) (v : L2) : B.action (B.lift x) v = v := by
  rw [action, characterTwist_apply, B.fixed _ (B.lift_mem x) (B.theta_lift hθ x),
    Circle.coe_one, one_smul]
  let Λ := canonicalRationalSubgroup F G
  have hmem : B.lift x ∈ Λ := (le_sup_left : canonicalSubgroup F G ≤ Λ) (B.lift_mem x)
  have hq (q : LeftCosetSpace Λ) : LeftCosetSpace.rightTranslate Λ (B.lift x) q = q := by
    obtain ⟨g, rfl⟩ := LeftCosetSpace.mk_surjective Λ q
    rw [LeftCosetSpace.rightTranslate_mk,
      Subgroup.mem_center_iff.mp (canonicalSubgroup_le_center F G (B.lift_mem x)) g]
    exact LeftCosetSpace.mk_subgroup_mul Λ ⟨_, hmem⟩ g
  apply Lp.ext
  refine (coeFn_rationalQuotientL2RightTranslate F G _
    (canonicalMeasure_rightInvariant F G centralSplitTorusCharacter hG) (B.lift x) v).trans ?_
  exact Filter.Eventually.of_forall fun q => congrArg (v : LeftCosetSpace Λ → ℂ) (hq q)

variable [MeasurableSpace A] [BorelSpace A]

/-- A measure on the zero-height coset with normalization fixed by the ambient
Haar measure and the inner product volume on heights. -/
structure Slice where
  measure : Measure H
  sfinite : SFinite measure
  zero : ∀ᵐ g ∂measure, B.height g = 0
  product : MeasurePreserving (fun p : H × A => p.1 * B.lift p.2) (measure.prod volume) μ

attribute [instance] Slice.sfinite

/-- The fibre through `a⁻¹` with the matching normalization exists. -/
theorem nonempty_slice : Nonempty (Slice B) := by
  let : MeasurableSpace (Multiplicative A) := ‹MeasurableSpace A›
  let : BorelSpace (Multiplicative A) := ‹BorelSpace A›
  let m : Measure (Multiplicative A) := (volume : Measure A)
  have hm : m.IsHaarMeasure :=
    { toIsFiniteMeasureOnCompacts := inferInstanceAs (IsFiniteMeasureOnCompacts (volume : Measure A))
      toIsOpenPosMeasure := inferInstanceAs (Measure.IsOpenPosMeasure (volume : Measure A))
      map_mul_left_eq_self := fun x => (measurePreserving_add_left (volume : Measure A) x.toAdd).map_eq }
  obtain ⟨ν, hν, hz, hp⟩ := B.split.exists_fibre μ m B.a
  refine ⟨ν, hν, ?_, hp⟩
  filter_upwards [hz] with g hg
  change B.project (characterLog F G (B.a * g)) = 0 at hg
  rw [characterLog_mul] at hg
  exact hg

/-- Pull the normalized test back to the zero fibre times the heights. -/
def Datum.splitTest (f : H → ℂ) (q : H × A) : ℂ :=
  (centralDeterminant B.θa : ℂ)⁻¹ * f (q.1 * B.lift q.2)

omit [MeasurableSpace A] [BorelSpace A] in
theorem Datum.splitTest_zero (f : H → ℂ) (g : H) :
    B.splitTest f (g, 0) = (centralDeterminant B.θa : ℂ)⁻¹ * f g := by
  simp [splitTest]

omit [MeasurableSpace A] [BorelSpace A] in
theorem Datum.continuous_splitTest {f : H → ℂ} (hf : Continuous f) :
    Continuous (B.splitTest f) :=
  continuous_const.mul (hf.comp (continuous_fst.mul (B.continuous_lift.comp continuous_snd)))

namespace Slice

variable {B} (S : Slice B) {f : AdelicGroupPoints F G → ℂ}

theorem integrable_splitTest (hf : Integrable f μ) :
    Integrable (B.splitTest f) (S.measure.prod volume) :=
  (S.product.integrable_comp_of_integrable hf).const_mul _

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ρ : Representation ℂ (AdelicGroupPoints F G) E}
  (hm : ∀ y, AEStronglyMeasurable (fun g => ρ g y) Measure.haar)
  (hz : ∀ x y, ρ (B.lift x) y = y)

include hm hz in
/-- The orbit maps on the fibre are measurable because the pulled-back orbit
maps on the product are constant in the height coordinate. -/
theorem orbit (y : E) : AEStronglyMeasurable (fun g => ρ g y) S.measure := by
  apply AEStronglyMeasurable.of_comp_fst _ (show (volume : Measure A) ≠ 0 from NeZero.ne _)
  apply ((hm y).comp_measurePreserving S.product).congr
  refine Filter.Eventually.of_forall fun p => ?_
  change ρ (p.1 * B.lift p.2) y = ρ p.1 y
  rw [map_mul, Module.End.mul_apply, hz]

variable [CompleteSpace E]

/-- Convert the full adelic operator at every frequency to the operator of the
partial Fourier transform. No assumption of a separated test is necessary. -/
theorem integrated_eq (hρ : ∀ g y, ‖ρ g y‖ = ‖y‖) (hf : Integrable f μ) (p : A) :
    integratedOperator μ hρ hm (B.test f p) (B.integrable_test hf p) =
      heightTwistedOperator S.measure hρ (S.orbit hm hz) (S.integrable_splitTest hf) p := by
  ext y
  have hi : Integrable (fun g => B.test f p g • ρ g y) μ := by
    have ht := B.integrable_test hf p
    refine (ht.norm.mul_const ‖y‖).mono' (ht.aestronglyMeasurable.smul (hm y)) ?_
    exact Filter.Eventually.of_forall fun g => by simp only [norm_smul, hρ, le_refl]
  have hprod := S.product.integrable_comp_of_integrable hi
  have hmap := hi.aestronglyMeasurable
  rw [← S.product.map_eq] at hmap
  rw [integratedOperator_apply, heightTwistedOperator_apply, ← S.product.map_eq,
    integral_map S.product.measurable.aemeasurable hmap]
  change (∫ q, ((fun g => B.test f p g • ρ g y) ∘
    (fun q : H × A => q.1 * B.lift q.2)) q ∂S.measure.prod volume) = _
  rw [integral_prod _ hprod]
  apply integral_congr_ae
  filter_upwards [S.zero] with g hg
  dsimp only [Function.comp_apply]
  rw [heightFourier_apply, ← integral_smul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only [Datum.splitTest]
  rw [B.test_apply, B.height_mul_lift, hg, zero_add, map_mul, Module.End.mul_apply, hz,
    mul_comm (centralDeterminant B.θa : ℂ)⁻¹, mul_assoc]

end Slice
end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
