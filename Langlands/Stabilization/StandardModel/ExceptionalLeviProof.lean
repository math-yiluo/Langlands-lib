import Langlands.Stabilization.StandardModel.ExceptionalLevi

/-! # Projecting the exceptional packet to the Levi sign -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Langlands.Global Langlands.Archimedean Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Tempered Global ExceptionalFamilies ExceptionalLevi

universe m k z

namespace ExceptionalLevi

variable {C : ComponentTerms.{0,0}} (P : Packet.{k} C)

private theorem sign_square (a : ℤˣ) : ((a : ℤ) : ℂ) * ((a : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or a with h | h <;> norm_num [h]

private theorem value_mul (i : P.I) (x y : C.S) :
    value P i (x * y) = value P i x * value P i y := by
  simp only [value, map_mul, Units.val_mul, Int.cast_mul]

private theorem double_shift (i : P.I) (x : C.S) :
    value P i (C.sPsi * (C.sPsi * x)) = value P i x := by
  rw [value_mul, value_mul, ← mul_assoc]
  exact (congrArg (· * value P i x) (sign_square (P.pairing i (P.toLevi C.sPsi)))).trans
    (one_mul _)

private theorem projection (i : P.I) : (multiplicity P i : ℂ) =
    (P.m : ℂ) / Fintype.card P.S * ∑ x : C.S, ((C.sign x : ℤ) : ℂ) * value P i x := by
  by_cases he : P.pairing i = P.epsilon
  · have h (x : C.S) : ((C.sign x : ℤ) : ℂ) * value P i x = 1 := by
      rw [P.sign, value, he]
      exact sign_square _
    simp only [multiplicity, ite_eq_left he, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, Fintype.card_congr P.toLevi.toEquiv]
    exact (div_mul_cancel₀ _ (by exact_mod_cast Fintype.card_ne_zero (α := P.S))).symm
  obtain ⟨s, hs⟩ : ∃ s, P.pairing i s ≠ P.epsilon s := by
    by_contra! h
    exact he (MonoidHom.ext h)
  obtain ⟨y, rfl⟩ := P.toLevi.surjective s
  let χ (x : C.S) := ((C.sign x : ℤ) : ℂ) * value P i x
  have hne : χ y ≠ 1 := by
    unfold χ value
    rw [P.sign]
    rcases Int.units_eq_one_or (P.pairing i (P.toLevi y)) with h | h <;>
      rcases Int.units_eq_one_or (P.epsilon (P.toLevi y)) with h' | h' <;>
      first | exact (hs (h.trans h'.symm)).elim | norm_num [h, h']
  have hsum : χ y * ∑ x, χ x = ∑ x, χ x := by
    rw [Finset.mul_sum]
    apply Fintype.sum_bijective _ (Group.mulLeft_bijective y)
    intro x
    simp only [χ, value_mul, map_mul, Units.val_mul, Int.cast_mul]
    ring
  have hz : (∑ x, χ x) = 0 := eq_zero_of_mul_eq_self_left hne hsum
  rw [multiplicity, ite_eq_right he, Nat.cast_zero, hz, mul_zero]

private theorem normalize (i : P.I) (c : ℚ) (a b : ℂ) :
    (scale P c i : ℂ) * ((1 / 8 : ℂ) * (a - b)) =
      (c : ℂ) * ∑ x : C.S, ((C.sign x : ℤ) : ℂ) * (value P i x * a - value P i x * b) := by
  unfold scale
  push_cast
  rw [projection]
  simp only [← mul_sub, ← mul_assoc, ← Finset.sum_mul]
  have hm : (P.m : ℂ) ≠ 0 := by exact_mod_cast P.positive.ne'
  have hs : (Fintype.card P.S : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := P.S)
  field_simp

end ExceptionalLevi

theorem exceptionalLevi : ExceptionalLeviStatement.{m,k,z} := by
  intro C P c hc
  refine ⟨projection P, fun i => ?_, ?_⟩
  · unfold scale
    positivity
  intro Q H _ _ M D T test he hs Y
  obtain ⟨U, hU⟩ := hs Y
  have ho (i : P.I) (hi : i ∉ U) : (T i).levi (test Y) = 0 ∧ (T i).twisted (test Y) = 0 := by
    simp [CompanionAction.levi, CompanionAction.twisted, hU i hi, operatorTrace_zero]
  have hx (x : C.S) : C.endo (C.sPsi * x) (Q.member Y) - C.op x (Q.member Y) =
      ∑ i ∈ U, (value P i x * (T i).levi (test Y) - value P i x * (T i).twisted (test Y)) := by
    rw [he.endoscopic, he.operator, Finset.sum_sub_distrib]
    simp only [double_shift]
    exact congrArg₂ (· - ·) (tsum_eq_sum (fun i hi => by rw [(ho i hi).1, mul_zero]))
      (tsum_eq_sum (fun i hi => by rw [(ho i hi).2, mul_zero]))
  have hzero (i : P.I) (hi : i ∉ U) : contribution P Q T test c Y i = 0 := by
    simp only [contribution, (ho i hi).1, (ho i hi).2, sub_zero, mul_zero]
  have heq : correction Q c Y = ∑ i ∈ U, contribution P Q T test c Y i := by
    simp only [correction, ComponentTerms.signedSum, hx, contribution, normalize, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [heq]
  exact hasSum_sum_of_ne_finset_zero hzero

end Langlands.Stabilization.StandardModel
