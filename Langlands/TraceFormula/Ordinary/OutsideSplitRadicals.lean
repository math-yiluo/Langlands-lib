import Langlands.TraceFormula.Ordinary.OutsideSplitNormalizer
import Langlands.TraceFormula.Ordinary.OutsideSplitStar

/-! The upper and lower unitriangular groups in the three-dimensional dual model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Classical Langlands.Endoscopy.Data Langlands.Endoscopy.Data.SL2EllipticTorus
open Langlands.Endoscopy.Parameter Langlands.Stabilization.Local.WeightedCharacters
open scoped Matrix.Norms.Operator

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual

def upperRadical : Subgroup (ComplexGL 3) where
  carrier := Set.range upper
  one_mem' := ⟨0, Units.ext upperMatrix_zero⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, Units.ext (upperMatrix_mul a b).symm⟩
  inv_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨-a, Units.ext rfl⟩

def lowerRadical : Subgroup (ComplexGL 3) where
  carrier := Set.range lower
  one_mem' := ⟨0, Units.ext lowerMatrix_zero⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, Units.ext (lowerMatrix_mul a b).symm⟩
  inv_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨-a, Units.ext rfl⟩

theorem mem_upperRadical (g : ComplexGL 3) :
    g ∈ upperRadical ↔ g ∈ dualGroup ∧ (∀ i, g.val i i = 1) ∧
      g.val 1 0 = 0 ∧ g.val 2 0 = 0 ∧ g.val 2 1 = 0 := by
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨upper_mem a, fun i => ?_, rfl, rfl, rfl⟩
    fin_cases i <;> rfl
  · rintro ⟨hg, hd, h10, h20, h21⟩
    have he (i j : Fin 3) := (orth_entry g.val i j).symm.trans
      (congrArg (fun M : Mat 3 => M i j) (dualGroup_orthogonal hg).1)
    have h1 := he 1 2
    have h2 := he 2 2
    simp [hd, h21, formMatrix] at h1 h2
    refine ⟨g.val 1 2 / 2, Units.ext ?_⟩
    change upperMatrix _ = g.val
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upperMatrix, hd, h10, h20, h21]
    · linear_combination -h1
    · linear_combination -h2 / 2
    · ring

theorem mem_lowerRadical (g : ComplexGL 3) :
    g ∈ lowerRadical ↔ g ∈ dualGroup ∧ (∀ i, g.val i i = 1) ∧
      g.val 0 1 = 0 ∧ g.val 0 2 = 0 ∧ g.val 1 2 = 0 := by
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨lower_mem a, fun i => ?_, rfl, rfl, rfl⟩
    fin_cases i <;> rfl
  · rintro ⟨hg, hd, h01, h02, h12⟩
    have hs : star g ∈ upperRadical := by
      rw [mem_upperRadical]
      exact ⟨star_dual hg, by simp [Units.coe_star, Matrix.star_apply, hd, h01, h02, h12]⟩
    obtain ⟨a, ha⟩ := hs
    exact ⟨(starRingEnd ℂ) a, by rw [← star_upper, ha, star_star]⟩

private theorem upper_deriv : HasDerivAt upperMatrix rootVector 0 := by
  have hd : HasDerivAt (fun t => Matrix.of.symm (upperMatrix t))
      (Matrix.of.symm rootVector) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    fin_cases i <;> fin_cases j <;> simp [upperMatrix, rootVector] <;>
      first | exact hasDerivAt_const _ _ | exact hasDerivAt_const_mul _ |
        simpa using (hasDerivAt_const_mul (-2 : ℂ) (x := 0)) |
        simpa using (((hasDerivAt_id' (0 : ℂ)).pow 2).const_mul (-2))
  let e : (Fin 3 → Fin 3 → ℂ) →ₗ[ℂ] Mat 3 := (Matrix.ofLinearEquiv ℂ).toLinearMap
  exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hd

theorem lie_upperRadical : matrixLie upperRadical = positive.space := by
  rw [positive_space]
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr
    ⟨upper, fun a => ⟨a, rfl⟩, Units.ext upperMatrix_zero, upper_deriv⟩)
  rintro X ⟨c, hc, h0, hd⟩
  let a := fun t => (c t).val 1 2 / 2
  have ha : HasDerivAt a (X 1 2 / 2) 0 := by
    let e : Mat 3 →ₗ[ℂ] ℂ := Matrix.entryLinearMap ℂ ℂ 1 2
    exact (e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hd).div_const 2
  have he : (fun t => (c t).val) = upperMatrix ∘ a := by
    funext t
    unfold Function.comp a
    obtain ⟨b, hb⟩ := hc t
    rw [← hb]
    change upperMatrix b = upperMatrix (2 * b / 2)
    congr 1
    ring
  rw [he] at hd
  exact Submodule.mem_span_singleton.mpr ⟨X 1 2 / 2, (upper_deriv.scomp_of_eq 0 ha
    (by simp [a, h0])).unique hd⟩

private theorem weyl_upper (a : ℂ) : weyl * upper a * weyl⁻¹ = lower (-a) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weyl, SL2EllipticTorus.weylMatrix, upper, lower, upperMatrix, lowerMatrix,
      Matrix.mul_apply, Fin.sum_univ_three]

private theorem weyl_lower (a : ℂ) : weyl * lower a * weyl⁻¹ = upper (-a) := by
  rw [show lower a = weyl * upper (-a) * weyl⁻¹ by rw [weyl_upper, neg_neg],
    weyl_inv, ← mul_assoc, ← mul_assoc, weyl_mul_self, one_mul, mul_assoc, weyl_mul_self, mul_one]

private theorem weylMatrix_ad (X : Mat 3) : weylMatrix X = matrixAd weyl X := by
  change weyl.val * X * (weyl⁻¹).val = weyl.val * (X * (weyl⁻¹).val)
  exact mul_assoc _ _ _

theorem lie_lowerRadical : matrixLie lowerRadical = negative.space := by
  have h₁ : ∀ g ∈ upperRadical, Units.mapEquiv weylMatrix.toMulEquiv g ∈ lowerRadical := by
    rintro _ ⟨a, rfl⟩
    rw [weylMatrix_apply, weyl_upper]
    exact ⟨_, rfl⟩
  have h₂ : ∀ g ∈ lowerRadical, Units.mapEquiv weylMatrix.toMulEquiv g ∈ upperRadical := by
    rintro _ ⟨a, rfl⟩
    rw [weylMatrix_apply, weyl_lower]
    exact ⟨_, rfl⟩
  apply le_antisymm
  · intro X hX
    have he := Adjoint.map_lie weylMatrix h₂ hX
    rw [lie_upperRadical] at he
    rw [weylMatrix_ad] at he
    have hh := (weylEquiv ⟨_, he⟩).property
    change matrixAd weyl (matrixAd weyl X) ∈ negative.space at hh
    rwa [← Adjoint.ad_mul, weyl_mul_self, Adjoint.ad_one] at hh
  · intro X hX
    have he : weylMatrix X ∈ matrixLie upperRadical := by
      rw [lie_upperRadical, weylMatrix_ad]
      exact (weylEquiv.symm ⟨X, hX⟩).property
    have hh := Adjoint.map_lie weylMatrix h₁ he
    rwa [weylMatrix_ad, weylMatrix_ad, ← Adjoint.ad_mul, weyl_mul_self, Adjoint.ad_one] at hh

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
