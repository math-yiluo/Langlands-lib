import Langlands.TraceFormula.QuotientRightRegular
import Mathlib.Analysis.Complex.Circle

/-!
# Unitary character multiplication on a left quotient

A continuous unitary character trivial on the subgroup gives a unitary multiplier
on the quotient L² space. Its covariance is for positive right translation.
-/

noncomputable section

universe uG

namespace Langlands.TraceFormula

open Filter MeasureTheory Langlands.QuotientIntegration

variable {G : Type uG} [Group G] (Γ : Subgroup G) (ω : G →* Circle)
  (hΓ : ∀ g ∈ Γ, ω g = 1)

/-- The unitary character as a function on left cosets. -/
def quotientUnitaryWeight : LeftQuotient Γ → Circle :=
  descend Γ ω fun γ x => by rw [map_mul, hΓ γ γ.property, one_mul]

@[simp] theorem quotientUnitaryWeight_mk (x : G) :
    quotientUnitaryWeight Γ ω hΓ (Quotient.mk _ x) = ω x := rfl

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem continuous_quotientUnitaryWeight (hω : Continuous ω) :
    Continuous (quotientUnitaryWeight Γ ω hΓ) :=
  (leftQuotient_isOpenQuotientMap Γ).isQuotientMap.continuous_iff.mpr hω

theorem quotientUnitaryWeight_rightTranslate (g : G) (q : LeftQuotient Γ) :
    quotientUnitaryWeight Γ ω hΓ (rightTranslate Γ g q) =
      quotientUnitaryWeight Γ ω hΓ q * ω g := by
  induction q using Quotient.inductionOn with
  | h x => simpa only [rightTranslate_mk, quotientUnitaryWeight_mk] using ω.map_mul x g

section L2

variable {X : Type uG} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {w : X → Circle} (hw : Continuous w) (ν : Measure X)

include hw in
private theorem memLp_circleWeight (f : Lp ℂ 2 ν) :
    MemLp (fun q => (w q : ℂ) * f q) 2 ν := by
  refine (Lp.memLp f).of_le_mul (c := 1)
    (hw.subtype_val.measurable.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) ?_
  exact Eventually.of_forall fun q => by rw [norm_mul, Circle.norm_coe]

private def circleWeightIsometry : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 ν where
  toFun f := (memLp_circleWeight hw ν f).toLp (fun q => (w q : ℂ) * f q)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(memLp_circleWeight hw ν (f + g)).coeFn_toLp,
      (memLp_circleWeight hw ν f).coeFn_toLp, (memLp_circleWeight hw ν g).coeFn_toLp,
      Lp.coeFn_add f g, Lp.coeFn_add ((memLp_circleWeight hw ν f).toLp _)
        ((memLp_circleWeight hw ν g).toLp _)] with q hfg hf hg ha hb
    simp only [hfg, hb, Pi.add_apply, ha, hf, hg, mul_add]
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [(memLp_circleWeight hw ν (a • f)).coeFn_toLp,
      (memLp_circleWeight hw ν f).coeFn_toLp, Lp.coeFn_smul a f,
      Lp.coeFn_smul a ((memLp_circleWeight hw ν f).toLp _)] with q haf hf ha hb
    simp only [RingHom.id_apply, haf, hb, ha, Pi.smul_apply, hf, smul_eq_mul, mul_left_comm]
  norm_map' f := by
    change ‖(memLp_circleWeight hw ν f).toLp (fun q => (w q : ℂ) * f q)‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (memLp_circleWeight hw ν f).aestronglyMeasurable
      (Lp.aestronglyMeasurable f) (Eventually.of_forall fun q => ?_)
    rw [norm_mul, Circle.norm_coe, one_mul]

private theorem circleWeightIsometry_coeFn (f : Lp ℂ 2 ν) :
    (circleWeightIsometry hw ν f : X → ℂ) =ᵐ[ν] fun q => (w q : ℂ) * f q :=
  (memLp_circleWeight hw ν f).coeFn_toLp

private theorem circleWeightIsometry_comp_eq_self {w' : X → Circle} (hw' : Continuous w')
    (h : ∀ q, w q * w' q = 1) (f : Lp ℂ 2 ν) :
    circleWeightIsometry hw ν (circleWeightIsometry hw' ν f) = f := by
  apply Lp.ext
  filter_upwards [circleWeightIsometry_coeFn hw ν (circleWeightIsometry hw' ν f),
    circleWeightIsometry_coeFn hw' ν f] with q h₁ h₂
  rw [h₁, h₂, ← mul_assoc]
  simpa only [Circle.coe_mul, Circle.coe_one, one_mul] using
    congrArg (fun z : Circle => (z : ℂ) * f q) (h q)

end L2

variable [MeasurableSpace (LeftQuotient Γ)] [BorelSpace (LeftQuotient Γ)]
  (ν : Measure (LeftQuotient Γ)) (hω : Continuous ω)

/-- Multiplication by `ω(x)` on the actual `L²(Γ \ G, ν)`, with reciprocal inverse. -/
def quotientCharacterMultiplier : Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 ν :=
  let hw := continuous_quotientUnitaryWeight Γ ω hΓ hω
  { toLinearEquiv :=
      { toLinearMap := (circleWeightIsometry hw ν).toLinearMap
        invFun := circleWeightIsometry hw.inv ν
        left_inv := fun f =>
          circleWeightIsometry_comp_eq_self hw.inv ν hw
            (fun q => inv_mul_cancel (quotientUnitaryWeight Γ ω hΓ q)) f
        right_inv := fun f =>
          circleWeightIsometry_comp_eq_self hw ν hw.inv
            (fun q => mul_inv_cancel (quotientUnitaryWeight Γ ω hΓ q)) f }
    norm_map' := (circleWeightIsometry hw ν).norm_map }

theorem quotientCharacterMultiplier_coeFn (f : Lp ℂ 2 ν) :
    (quotientCharacterMultiplier Γ ω hΓ ν hω f : LeftQuotient Γ → ℂ) =ᵐ[ν]
      fun q => (quotientUnitaryWeight Γ ω hΓ q : ℂ) * f q :=
  circleWeightIsometry_coeFn (continuous_quotientUnitaryWeight Γ ω hΓ hω) ν f

theorem quotientCharacterMultiplier_symm_coeFn (f : Lp ℂ 2 ν) :
    ((quotientCharacterMultiplier Γ ω hΓ ν hω).symm f : LeftQuotient Γ → ℂ) =ᵐ[ν]
      fun q => ↑((quotientUnitaryWeight Γ ω hΓ q)⁻¹ : Circle) * f q :=
  circleWeightIsometry_coeFn (continuous_quotientUnitaryWeight Γ ω hΓ hω).inv ν f

variable (hν : ∀ g : G, MeasurePreserving (rightTranslate Γ g) ν ν)

/-- With positive right translation, multiplication by the weight satisfies
`R(g) M = ω(g) M R(g)`. -/
def QuotientCharacterMultiplierCovarianceStatement : Prop :=
  ∀ (g : G) (f : Lp ℂ 2 ν),
    quotientRightRegular Γ ν hν g (quotientCharacterMultiplier Γ ω hΓ ν hω f) =
      (ω g : ℂ) • quotientCharacterMultiplier Γ ω hΓ ν hω
        (quotientRightRegular Γ ν hν g f)

theorem quotientCharacterMultiplier_covariance :
    QuotientCharacterMultiplierCovarianceStatement Γ ω hΓ ν hω hν := by
  intro g f
  let M := quotientCharacterMultiplier Γ ω hΓ ν hω
  let R := quotientRightRegular Γ ν hν g
  apply Lp.ext
  filter_upwards [quotientRightRegular_coeFn Γ ν hν g (M f),
    (hν g).quasiMeasurePreserving.ae_eq_comp (quotientCharacterMultiplier_coeFn Γ ω hΓ ν hω f),
    Lp.coeFn_smul (ω g : ℂ) (M (R f)),
    quotientCharacterMultiplier_coeFn Γ ω hΓ ν hω (R f),
    quotientRightRegular_coeFn Γ ν hν g f] with q hRM hM hsmul hMR hR
  rw [hRM, hsmul, Pi.smul_apply, hMR]
  rw [Function.comp_apply, Function.comp_apply] at hM
  rw [hM, show R f q = f (rightTranslate Γ g q) from hR,
    quotientUnitaryWeight_rightTranslate, Circle.coe_mul, smul_eq_mul]
  ac_rfl

end Langlands.TraceFormula
