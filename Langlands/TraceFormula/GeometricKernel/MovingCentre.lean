import Langlands.TraceFormula.GeometricKernel.FullMeasures
import Langlands.Stabilization.TwistedElliptic.SplitCentreProof
import Langlands.Stabilization.TwistedElliptic.NormalizedExpansion
import Langlands.Global.AdelicLocalFinitenessSiegelRepresentatives

/-! # Logarithmic coordinates and the determinant on the moving centre -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open BaseChange GroupScheme Global AdelicGroupPoints RestrictionSplitCentre QuotientIntegration
  Stabilization.TwistedElliptic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (hG : IsConnectedReductive G) (θ : G ≅ G)

local notation "Z" => canonicalSubgroup F G
local notation "U" => fixedPositiveCentre θ
local notation "Q" => LeftQuotient (U)
local notation "W" => RealCharacterDual F G
local notation "E" => Fin (Module.finrank ℝ (MovingHaar.Space θ)) → ℝ

attribute [local instance] leftQuotient_borelSpace
attribute [local instance high] leftQuotientMeasurableSpace

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- Coordinates on the real character dual modulo the fixed space. -/
def movingCoordinates :
    MovingHaar.Space θ ≃ₗ[ℝ] (E) := by
  have := (finiteDimensional_and_bijective hG).1
  exact (Module.finBasis ℝ (MovingHaar.Space θ)).equivFun

local notation "e" => movingCoordinates hG θ
local notation "π₀" => Submodule.mkQ (fixedSpace θ)

/-- Positive central logarithm modulo the fixed subspace, in real coordinates. -/
def movingLog (z : Z) : E := e (π₀ (characterLog F G z.val))

local notation "ℓ" => movingLog hG θ

theorem movingLog_mul (z w : Z) : ℓ (z * w) = ℓ z + ℓ w := by
  simp only [movingLog,Subgroup.coe_mul,characterLog_mul,map_add]

theorem movingLog_eq_iff (z w : Z) : ℓ z = ℓ w ↔ w * z⁻¹ ∈ U := by
  rw [mem_fixedPositiveCentre_iff_log hG θ,Subgroup.coe_mul,Subgroup.coe_inv,
    characterLog_mul,characterLog_inv,← sub_eq_add_neg]
  unfold movingLog
  rw [(e).injective.eq_iff,eq_comm,Submodule.mkQ_apply,Submodule.mkQ_apply,
    Submodule.Quotient.eq,LinearMap.mem_ker,splitDifference,LinearMap.sub_apply,
    LinearMap.id_apply,sub_eq_zero]

private theorem continuous_movingLog : Continuous (ℓ) := by
  have := (finiteDimensional_and_bijective hG).1
  exact ((e).toLinearMap.comp (π₀)).continuous_of_finiteDimensional.comp
    ((continuous_characterLog F G).comp continuous_subtype_val)

private theorem movingLog_section :
    ∃ g : (E) → (Z), Continuous g ∧ ∀ v, ℓ (g v) = v := by
  let l := (e).toLinearMap.comp (π₀)
  have hs : Function.Surjective l := (e).surjective.comp (fixedSpace θ).mkQ_surjective
  obtain ⟨g,hg⟩ := l.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  let a := positiveCentreLogEquiv F G hG
  refine ⟨fun v => a.symm (Multiplicative.ofAdd (g v)),
    a.symm.continuous.comp g.continuous_of_finiteDimensional,?_⟩
  intro v
  have he := a.apply_symm_apply (Multiplicative.ofAdd (g v))
  rw [show a = positiveCentreLogEquiv F G hG from rfl,positiveCentreLogEquiv_apply] at he
  change characterLog F G (a.symm (Multiplicative.ofAdd (g v))).val = g v at he
  unfold movingLog
  rw [he]
  exact DFunLike.congr_fun hg v

/-- The actual left quotient of the positive centre in logarithmic coordinates. -/
def movingChart : (Q) ≃ₜ (E) :=
  let g := (movingLog_section hG θ).choose
  let hg := (movingLog_section hG θ).choose_spec
  { toFun := Quotient.lift (ℓ) fun x y h => (movingLog_eq_iff hG θ x y).mpr
      (QuotientGroup.rightRel_apply.mp h)
    invFun v := Quotient.mk _ (g v)
    left_inv q := by
      induction q using Quotient.inductionOn with
      | h z =>
          exact (leftQuotient_mk_eq_mk_iff _ _ _).mpr
            ((movingLog_eq_iff hG θ _ _).mp (hg.2 ((ℓ) z)))
    right_inv := hg.2
    continuous_toFun := Continuous.quotient_lift (continuous_movingLog hG θ) _
    continuous_invFun := continuous_quotient_mk'.comp hg.1 }

local notation "k" => movingChart hG θ

@[simp] theorem movingChart_mk (z : Z) : k (Quotient.mk _ z) = ℓ z := rfl

/-- The positive central multiplier arising from twisted conjugation by `z`. -/
def centreShift (z : Z) : Z :=
  ⟨adelicPointsIso F θ z.val * z.val⁻¹,
    (Z).mul_mem (map_mem_canonicalSubgroup θ z.property) ((Z).inv_mem z.property)⟩

theorem movingLog_shift (z : Z) :
    ℓ (centreShift θ z) = MovingHaar.difference (e) (ℓ z) := by
  unfold movingLog MovingHaar.difference
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  change e (π₀ (characterLog F G (AdelicGroupPoints.map F G G θ.hom z.val * z.val⁻¹))) =
    e (π₀ (splitDifference θ (characterLog F G z.val)))
  rw [characterLog_mul,characterLog_inv,characterLog_map,splitDifference,LinearMap.sub_apply,
    LinearMap.id_apply,sub_eq_add_neg]

variable (hr : SplitRegular θ)

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
include hr in
private theorem movingDifference_bijective : Function.Bijective (MovingHaar.difference (e)) :=
  (e).bijective.comp (((Module.End.isUnit_iff _).mp hr).comp (e).symm.bijective)

/-- The automorphism `[z] ↦ [θ(z) z⁻¹]` of the moving quotient. -/
def movingShift (hr : SplitRegular θ) : (Q) ≃ₜ (Q) :=
  let d := LinearEquiv.ofBijective _ (movingDifference_bijective hG θ hr)
  (k).trans (d.toContinuousLinearEquiv.toHomeomorph.trans (k).symm)

local notation "s₀" => movingShift hG θ hr

theorem movingChart_shift (q : Q) : k (s₀ q) = MovingHaar.difference (e) (k q) :=
  (k).apply_symm_apply _

theorem movingShift_mk (z : Z) : s₀ (Quotient.mk _ z) = Quotient.mk _ (centreShift θ z) := by
  apply (k).injective
  rw [movingChart_shift,movingChart_mk,movingChart_mk,movingLog_shift]

variable {hG θ} (T : CentreMeasures hG θ)

/-- Haar measure in the moving logarithmic coordinates with scale determined by
Weil disintegration of the positive centre. -/
def CentreMeasures.movingHaar : Measure (E) := Measure.map (k) T.moving

theorem CentreMeasures.movingHaar_addHaar : T.movingHaar.IsAddHaarMeasure := by
  have := T.haar
  have := fixedCentre_right θ T.fixed
  have h := T.compatible
  have : T.moving.Regular := h.regular
  have : T.moving.IsOpenPosMeasure := h.isOpenPosMeasure
  refine { toIsFiniteMeasureOnCompacts := Measure.IsFiniteMeasureOnCompacts.map T.moving (k)
           toIsOpenPosMeasure := (k).continuous.isOpenPosMeasure_map (k).surjective
           toIsAddLeftInvariant := ⟨fun v => ?_⟩ }
  obtain ⟨g,_,hg⟩ := movingLog_section hG θ
  have he : (fun w => v + w) ∘ (k) = (k) ∘ rightTranslate (U) (g v) := by
    funext q
    induction q using Quotient.inductionOn with
    | h z =>
      change v + ℓ z = ℓ (z * g v)
      rw [movingLog_mul,hg,add_comm]
  unfold movingHaar
  rw [Measure.map_map (measurable_const_add v) (k).continuous.measurable,he,
    ← Measure.map_map (k).continuous.measurable (rightTranslate (U) (g v)).continuous.measurable,
    (h.right_invariant (g v)).map_eq]

/-- Pushing the moving quotient measure forward by the central multiplier
contributes the inverse absolute determinant. -/
theorem CentreMeasures.map_movingShift (hr : SplitRegular θ) :
    Measure.map ((movingShift hG θ hr)) T.moving = Real.toNNReal (jacobian θ)⁻¹ • T.moving := by
  have := T.movingHaar_addHaar
  have hk : MeasurableEmbedding (k) := (k).toMeasurableEquiv.measurableEmbedding
  apply hk.map_injective
  have he : (k) ∘ ((movingShift hG θ hr)) = MovingHaar.difference (e) ∘ (k) := funext (movingChart_shift hG θ hr)
  rw [Measure.map_map (k).continuous.measurable ((movingShift hG θ hr)).continuous.measurable,he,
    ← Measure.map_map (MovingHaar.difference (e)).continuous_of_finiteDimensional.measurable
      (k).continuous.measurable,Measure.map_smul _ (k).continuous.measurable.aemeasurable]
  exact MovingHaar.pushforward (e) T.movingHaar hr

end Langlands.TraceFormula.GeometricKernel.Adelic
