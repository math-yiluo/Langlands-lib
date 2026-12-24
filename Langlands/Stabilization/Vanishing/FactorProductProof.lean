import Langlands.Stabilization.Vanishing.FactorProduct
import Langlands.Stabilization.Vanishing.RelativeComparisonProof
import Mathlib.Algebra.BigOperators.Fin

/-! # Comparison of the normalized products -/

noncomputable section

namespace Langlands.Stabilization.Vanishing

universe u v w

/-- The local comparison at a place in `V`, from `relativeComparison`. -/
theorem LocalComparison.eq {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    {Z : Type v} [CommGroup Z] {z : Z} {χ : Z →* ℂˣ} {x y r : ℂˣ}
    (L : LocalComparison Γ z χ x y r) : y = (χ z)⁻¹ * x * r := by
  have h := (relativeComparison L.a L.b L.c L.d L.p L.frame).2.2 z L.shifted L.shift
  rwa [L.character, ← L.original, ← L.intermediate, ← L.translated] at h

/-- The two changes of splitting at an outside place agree. -/
theorem OutsideComparison.eq {x a y b : ℂˣ} (O : OutsideComparison x a y b) :
    x / a = y / b := by
  refine (congrArg₂ (· / ·) O.old.global_eq O.old.compact_eq).trans
    (Eq.trans ?_ (congrArg₂ (· / ·) O.new.global_eq O.new.compact_eq).symm)
  rw [O.old.constant O.old.point (O.toOld O.regular),
    O.new.constant O.new.point (O.toNew O.regular), O.global_levi, O.compact_levi]

/-- The adelic identity (9.13). -/
theorem AdelicComparison.eq {d e r x y : ℂˣ} (a : AdelicComparison d e (r * (x / y))) :
    r * y⁻¹ * e⁻¹ = x⁻¹ * d⁻¹ := by
  have h := a.local_global
  rw [map_mul, a.natural_left, a.natural_right, map_inv, ← a.first, ← a.second] at h
  calc
    _ = x⁻¹ * (r * (x / y)) * e⁻¹ := by
      rw [div_eq_mul_inv, mul_left_comm x⁻¹, inv_mul_cancel_left]
    _ = _ := by rw [h, ← mul_assoc, mul_inv_cancel_right]

namespace FactorProduct

variable {I O : Type w} [Fintype I] [Fintype O] (P : FactorProduct I O)

omit [Fintype I] [Fintype O] in
private theorem outside_div (o : O) :
    (∏ k, P.outside o k) / P.compact o = P.outside o 0 / P.compactI o * (P.absolute o)⁻¹ := by
  rw [Fin.prod_univ_three, compact, div_eq_iff_eq_mul, div_eq_mul_inv]
  symm
  calc
    _ = P.outside o 0 * ((P.compactI o)⁻¹ * P.compactI o) * P.outside o 1 *
        ((P.absolute o)⁻¹ * P.absolute o) * P.outside o 2 := by
          simp only [mul_comm, mul_left_comm, mul_assoc]
    _ = _ := by simp

/-- The canonical value as the product of the numerators, the changes of
splitting outside `V` and the residual part (9.8). -/
theorem value_eq (hp : P.Rational) (N : I → Fin 3 → ℂˣ) :
    P.value N = (∏ i, ∏ k, N i k) * (∏ o, P.outside o 0 / P.compactI o) * P.residual := by
  have h : (∏ i, ∏ k, P.base i k)⁻¹ = ∏ o, ∏ k, P.outside o k := by
    rw [Finset.prod_comm, ← Finset.prod_inv_distrib, Finset.prod_comm (s := Finset.univ (α := O))]
    exact Finset.prod_congr rfl fun k _ => inv_eq_of_mul_eq_one_right (hp k)
  have h' : (∏ o, ∏ k, P.outside o k) / (∏ o, P.compact o) =
      (∏ o, P.outside o 0 / P.compactI o) * (∏ o, P.absolute o)⁻¹ := by
    rw [← Finset.prod_div_distrib]
    simp only [P.outside_div, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  simp only [value, residual, Finset.prod_mul_distrib, Finset.prod_div_distrib]
  rw [div_eq_mul_inv, h]
  rw [div_eq_mul_inv, Finset.prod_div_distrib] at h'
  rw [mul_right_comm _ _ ((∏ o, P.compact o)⁻¹), mul_right_comm _ _ ((∏ o, P.compact o)⁻¹),
    mul_assoc _ _ ((∏ o, P.compact o)⁻¹), h']
  ac_rfl

end FactorProduct

/-- Proof of `FactorProductStatement`. -/
theorem factorProduct {I O : Type w} [Fintype I] [Fintype O]
    (Γ : I → Type u) [∀ i, Group (Γ i)] [∀ i, TopologicalSpace (Γ i)]
    (Z : I → Type v) [∀ i, CommGroup (Z i)] (z : ∀ i, Z i) (χ : ∀ i, Z i →* ℂˣ)
    (P Q : FactorProduct I O) (hp : P.Rational) (hq : Q.Rational)
    (R : I → ℂˣ) (hl : ∀ i, LocalComparison (Γ i) (z i) (χ i) (P.relative i) (Q.relative i) (R i))
    (ho : ∀ o, OutsideComparison.{u} (P.outside o 0) (P.compactI o) (Q.outside o 0) (Q.compactI o))
    (ha : AdelicComparison.{u} P.d Q.d ((∏ i, R i) * ∏ o, P.absolute o / Q.absolute o)) :
    FactorProductStatement Γ Z z χ P Q hp hq R hl ho ha := by
  have h := AdelicComparison.eq (x := ∏ o, P.absolute o) (y := ∏ o, Q.absolute o)
    (r := ∏ i, R i) (d := P.d) (e := Q.d) (by rw [← Finset.prod_div_distrib]; exact ha)
  have hr : Q.residual = (∏ i, χ i (z i))⁻¹ * P.residual := by
    unfold FactorProduct.residual
    simp only [fun i => (hl i).eq, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    rw [mul_assoc _ (∏ i, R i), mul_assoc, h]
    simp only [mul_assoc]
  refine ⟨h, hr, fun N => ?_⟩
  rw [P.value_eq hp, Q.value_eq hq, hr]
  simp only [fun o => (ho o).eq]
  ac_rfl

end Langlands.Stabilization.Vanishing
