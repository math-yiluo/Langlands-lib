import Langlands.TraceFormula.Ordinary.OutsideHeightDecay
import Langlands.TraceFormula.Ordinary.OutsideSplitSupport

/-! # The split torus height and the Hecke twist in the outside term -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
open CategoryTheory AlgebraicGeometry MeasureTheory Langlands.GMFamily
open scoped CategoryTheory.MonObj RealInnerProductSpace FourierTransform NNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual

variable (K : Type) [Field K]

/-- The exponent of an algebraic character in the one split coordinate. -/
def exponents : rationalCharacters (group K) ≃+ (Unit → ℤ) :=
  splitTorus.characterLatticeEquiv K Unit

def generator : rationalCharacters (group K) := (exponents K).symm (fun _ => 1)

theorem generator_eq : generator K = splitTorus.proj (Spec (CommRingCat.of K)) Unit () := by
  have h := splitTorus.characterLatticeEquiv_symm_eq K Unit (fun _ => 1)
  simp only [Finset.univ_unique, Finset.sum_singleton, one_smul] at h
  exact h

theorem generated (χ : rationalCharacters (group K)) :
    χ = exponents K χ () • generator K := by
  apply (exponents K).injective
  rw [map_zsmul (exponents K), generator, AddEquiv.apply_symm_apply]
  ext i
  cases i
  simp

variable [NumberField K]
local notation "A" => AdelicGroupPoints K (group K)

omit [NumberField K] in
private theorem eval_bijective : Function.Bijective (dualEval K (group K) (generator K)) := by
  constructor
  · intro x y h
    change x (generator K) = y (generator K) at h
    apply AddMonoidHom.ext
    intro χ
    rw [generated K χ, map_zsmul, map_zsmul, h]
  · intro x
    let l : rationalCharacters (group K) →+ ℝ :=
      { toFun := fun χ => (exponents K χ () : ℝ) * x
        map_zero' := by rw [(exponents K).map_zero]; simp
        map_add' := by intros; rw [(exponents K).map_add]; simp [add_mul] }
    refine ⟨l, ?_⟩
    change (exponents K (generator K) () : ℝ) * x = x
    simp [generator]

/-- The height coordinate reads the functional at the generator. -/
def heightChart : RealCharacterDual K (group K) ≃L[ℝ] ℝ where
  toLinearEquiv := LinearEquiv.ofBijective _ (eval_bijective K)
  continuous_toFun := continuous_dualEval _ _ _
  continuous_invFun := (LinearEquiv.ofBijective _ (eval_bijective K)).symm.toLinearMap.continuous_of_finiteDimensional

theorem heightChart_log (g : A) : heightChart K (characterLog K (group K) g) =
    Real.log ((IdeleAbsoluteValue.full K (adelicCoordinate K g) : ℝ≥0) : ℝ) := by
  change characterLog K (group K) g (generator K) = _
  rw [characterLog_apply, generator_eq]
  rfl

variable {K}

/-- The Fourier frequency giving the unitary norm twist of exponent `t`. -/
def frequency (t : ℝ) : ℝ := -t / (2 * Real.pi)

theorem onAdeles_twist (χ : HeckeCharacter K) (t : ℝ) (g : A) :
    onAdeles (twist χ t) g = (𝐞 (-⟪heightChart K (characterLog K (group K) g), frequency t⟫) : ℂ) *
      onAdeles χ g := by
  change (χ.onIdeles (adelicCoordinate K g) : ℂ) *
    ↑(HeckeCharacter.unitaryNormPower K t (ideleClassMap K (adelicCoordinate K g))) = _
  rw [mul_comm, HeckeCharacter.unitaryNormPower_apply, IdeleAbsoluteValue.ideleClass_class,
    heightChart_log, Real.fourierChar_apply, Real.inner_apply, frequency]
  have h : ∀ x : ℝ, 2 * Real.pi * -(x * (-t / (2 * Real.pi))) = t * x := by
    intro x
    field_simp
  rw [h]
  rfl

theorem toCenter_one {z : AdelicGroupPoints K (group K)}
    (hz : z ∈ canonicalSubgroup K (group K)) : toCenter K z = 1 := by
  let D := intrinsicNormOneDecomposition K (group K) (reductive K)
  obtain ⟨a, ha⟩ := (positiveCentreEquiv K (group K) (reductive K)).surjective ⟨z, hz⟩
  have he : D (a, 1) = z := by
    rw [show D (a, 1) = _ from intrinsicNormOneDecomposition_apply K (group K) (reductive K) (a, 1),
      Subgroup.coe_one, mul_one]
    exact congrArg Subtype.val ha
  apply Subtype.ext
  change (D.symm z).2 = 1
  rw [← he, ContinuousMulEquiv.symm_apply_apply]

variable (π : UnitaryClass.{0,0} (normOneSubgroup K (group K)))
  (hπ : π ∈ Set.range (mainTerm (reductive K)).classOf)

theorem bounded_discreteCharacter : BoundedCoefficient (onAdeles (discreteCharacter π hπ)) := by
  refine ⟨continuous_onAdeles _, fun g => (norm_onAdeles _ (discreteCharacter_unitary π hπ) g).le,
    fun g z hz => ?_⟩
  rw [map_mul]
  have he : onAdeles (discreteCharacter π hπ) z = 1 := by
    change (ideleCharacter π (adelicCoordinate K z) : ℂ) = 1
    rw [ideleCharacter_apply, toCenter_one hz, map_one, Circle.coe_one]
  rw [he, mul_one]

/-- The scalar test integral in the unitary orbit of a Hecke character. -/
def testTransform (χ : HeckeCharacter K) (f : A → ℂ) (t : ℝ) : ℂ :=
  ∫ g, f g * onAdeles (twist χ t) g ∂Measure.haar

theorem testTransform_eq (χ : HeckeCharacter K) (f : A → ℂ) (t : ℝ) :
    testTransform χ f t = heightPairing (heightChart K) f (onAdeles χ) (frequency t) := by
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  exact (congrArg (f g * ·) (onAdeles_twist χ t g)).trans
    ((mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm)

theorem frequency_bound (t : ℝ) :
    1 + ‖t‖ ≤ (2 * Real.pi) * (1 + ‖frequency t‖) := by
  have h : 0 < 2 * Real.pi := by positivity
  rw [frequency, norm_div, norm_neg, Real.norm_of_nonneg h.le, mul_add, mul_one,
    mul_div_cancel₀ _ h.ne']
  linarith [Real.pi_gt_three]

universe w

variable (D : DiscreteComponent.{w} K (group K)) {t : ℝ} {V : Finset (FinitePlace K)}
  {L : Submodule ℝ ℝ}

/-- Absolute convergence for a fixed discrete constituent and an arbitrary smooth
compactly supported adelic test on the split torus. -/
theorem integrable_of_support (hp : π ∈ D.support t) {q : (spectrum K).Family V}
    (hq : SelectedParameter D π q) (hL : L ∈ leviSpaces roots axis)
    (f : A → ℂ) (hf : IsAdelicSmoothFunction K (group K) f) (hk : HasCompactSupport f)
    (ν : Measure ↥(axis ⊓ Lᗮ)) [ν.IsAddHaarMeasure] :
    Integrable (fun x : ↥(axis ⊓ Lᗮ) => axisOutside (axisTranslate q x.val) L *
      testTransform (discreteCharacter π (occurs_main D hp)) f x.val) ν := by
  simp_rw [testTransform_eq]
  exact integrable_heightPairing (heightChart K) (reductive K) D.data.induction.hsmooth
    (estimate_of_support D hp hq hL) ν hf hk (bounded_discreteCharacter π (occurs_main D hp))
    (fun x => frequency x.val) (by unfold frequency; fun_prop) (by positivity : 0 ≤ 2 * Real.pi)
    (fun x => frequency_bound x.val)

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
