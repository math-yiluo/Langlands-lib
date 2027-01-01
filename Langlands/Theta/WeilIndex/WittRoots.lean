import Langlands.Theta.WeilIndex.WittGauss
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! # Root-of-unity values of the finite Weil character -/

noncomputable section

namespace Langlands.Theta.WittGauss

open Langlands.Witt
open scoped ComplexConjugate

universe u

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]

/-- The sum of two copies of a quadratic form represents its own negative
under this change of variables when `a² + b² = -1`. -/
theorem double_change (q : QuadraticForm k V) (a b : k) (x y : V) :
    q (a • x + b • y) + q (b • x + (-a) • y) = (a^2 + b^2) * (q x + q y) := by
  rw [QuadraticMap.map_add q, QuadraticMap.map_add q (b • x), q.map_smul, q.map_smul,
    q.map_smul, q.map_smul, q.polar_smul_left, q.polar_smul_left, q.polar_smul_right,
    q.polar_smul_right]
  simp only [smul_eq_mul]
  ring

private def doubleChangeEquiv (a b : k) (e : a^2 + b^2 = -1) : V × V ≃ V × V :=
  let f : V × V → V × V := fun p => (a • p.1 + b • p.2, b • p.1 + (-a) • p.2)
  have hs (p : V × V) : f (f p) = -p := by
    apply Prod.ext
    · change a • (a • p.1 + b • p.2) + b • (b • p.1 + (-a) • p.2) = -p.1
      calc
        _ = (a^2 + b^2) • p.1 := by module
        _ = _ := by rw [e, neg_one_smul]
    · change b • (a • p.1 + b • p.2) + (-a) • (b • p.1 + (-a) • p.2) = -p.2
      calc
        _ = (a^2 + b^2) • p.2 := by module
        _ = _ := by rw [e, neg_one_smul]
  { toFun := f
    invFun := fun p => -(f p)
    left_inv := fun p => by
      change -f (f p) = p
      rw [hs, neg_neg]
    right_inv := fun p => by
      change f (-f p) = p
      rw [← hs (f p), hs (f (f p)), hs p, neg_neg] }

variable [Finite k] {ψ : AddChar k ℂ}

/-- Conjugating the Gauss sum of a double does not change it. -/
theorem total_double_conj (ψ : AddChar k ℂ) (q : QuadraticForm k V) [Finite V] :
    conj (total ψ (q.prod q)) = total ψ (q.prod q) := by
  have : NeZero (ringChar k) := ⟨CharP.ringChar_ne_zero_of_finite k⟩
  obtain ⟨a, b, he⟩ := CharP.sq_add_sq k (ringChar k) (-1)
  push_cast at he
  let _ := Fintype.ofFinite (V × V)
  rw [total_eq, map_sum]
  refine Fintype.sum_equiv (doubleChangeEquiv (k := k) (V := V) a b he) _ _ ?_
  intro p
  change conj (ψ (q p.1 + q p.2)) =
    ψ (q ((a : k) • p.1 + (b : k) • p.2) + q ((b : k) • p.1 + (-(a : k)) • p.2))
  rw [double_change, he, neg_one_mul, AddChar.map_neg_eq_conj]

theorem onSpace_fourth (hψ : ψ ≠ 1) (P : Space k) : onSpace hψ P ^ 4 = 1 := by
  have : Finite P.V := Module.finite_of_finite k
  have e : (onSpace hψ (P.sum P))⁻¹ = onSpace hψ (P.sum P) := by
    apply Subtype.ext
    rw [Circle.coe_inv_eq_conj, onSpace_coe, map_div₀, Complex.conj_ofReal]
    exact congrArg (fun z => z / (‖total ψ (P.sum P).q‖ : ℂ)) (total_double_conj ψ P.q)
  rw [show 4 = 2 + 2 from rfl, pow_add, sq, ← onSpace_sum]
  exact (congrArg (· * onSpace hψ (P.sum P)) e.symm).trans (inv_mul_cancel _)

/-- On the full Witt group the finite Weil character takes fourth-root values. -/
theorem gamma_fourth (hψ : ψ ≠ 1) (w : Multiplicative (QW k)) : gamma hψ w ^ 4 = 1 := by
  have e : gamma hψ ^ 4 = 1 := by
    apply MonoidHom.toAdditiveRight.injective
    apply QW.hom_ext
    intro P
    change Additive.ofMul ((gamma hψ ^ 4) (.ofAdd (QW.ofSpace P))) = Additive.ofMul (1 : Circle)
    rw [MonoidHom.pow_apply, gamma_ofSpace, onSpace_fourth]
  simpa using DFunLike.congr_fun e w

/-- The finite Weil character with the eighth-root codomain of Appendix A.7. -/
def gammaEight (hψ : ψ ≠ 1) : Multiplicative (QW k) →* rootsOfUnity 8 ℂ :=
  (Circle.toUnits.comp (gamma hψ)).codRestrict _ fun w => by
    rw [mem_rootsOfUnity, MonoidHom.comp_apply, ← map_pow, show 8 = 4 + 4 from rfl, pow_add,
      gamma_fourth, one_mul, map_one]

theorem gammaEight_circle (hψ : ψ ≠ 1) :
    (rootsOfUnitytoCircle 8).comp (gammaEight hψ) = gamma hψ := rfl

variable [Invertible (2 : k)]

/-- The renormalized finite Weil character for the eighth-root pushout. -/
def gammaTildeEight (hψ : ψ ≠ 1) : Multiplicative (QW k) →* rootsOfUnity 8 ℂ :=
  gammaEight (half_ne_one hψ)

theorem gammaTildeEight_circle (hψ : ψ ≠ 1) :
    (rootsOfUnitytoCircle 8).comp (gammaTildeEight hψ) = gammaTilde hψ := rfl

end Langlands.Theta.WittGauss
