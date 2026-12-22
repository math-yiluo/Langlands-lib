import Langlands.TraceFormula.Ordinary.OutsideTheta

/-! # Removing the geometric denominators of theta Mellin transforms -/

noncomputable section
set_option autoImplicit false
open Langlands.Global.Hecke MeasureTheory Module

namespace Langlands.TraceFormula.Ordinary.OutsideRatios

theorem EntireOfFiniteOrder.sum {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ)
    (h : ∀ i ∈ S, EntireOfFiniteOrder (f i)) :
    EntireOfFiniteOrder (fun z => ∑ i ∈ S, f i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using EntireOfFiniteOrder.const 0
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

namespace Theta
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {D : DyadicCone E} {μ : Measure E} (T : D.ThetaData μ)

/-- Denominator of the continued sum of shell integrals. -/
def factor (s : ℂ) : ℂ := 1 - (T.ratio s)⁻¹

/-- The two shell sums occur at arguments differing by one. -/
def denominator (s : ℂ) : ℂ := factor T (s - 1) * factor T s

/-- The entire expression obtained by clearing both shell sums. -/
def numerator (s : ℂ) : ℂ :=
  (T.E1 s + T.E2 s) * denominator T s + T.B * T.J (s - 1) * factor T s -
    T.A * T.J s * factor T (s - 1)

theorem factor_order : EntireOfFiniteOrder (factor T) := by
  have h := EntireOfFiniteOrder.cpow_affine (c := (2 : ℂ)) two_ne_zero 0 (-(finrank ℝ E : ℂ))
  unfold factor
  simpa only [DyadicCone.ThetaData.ratio, mul_inv, ← Complex.cpow_neg, zero_add,
    neg_mul] using! (EntireOfFiniteOrder.const 1).sub ((EntireOfFiniteOrder.const T.l⁻¹).mul h)

theorem denominator_order : EntireOfFiniteOrder (denominator T) := by
  simpa only [← sub_eq_add_neg] using!
    ((factor_order T).translate (-1)).mul (factor_order T)

theorem numerator_order (h₁ : EntireOfFiniteOrder T.E1) (h₂ : EntireOfFiniteOrder T.E2) :
    EntireOfFiniteOrder (numerator T) := by
  have hJ := EntireOfFiniteOrder.shell T
  have hd := factor_order T
  simpa only [← sub_eq_add_neg] using! (((h₁.add h₂).mul (denominator_order T)).add
    (((EntireOfFiniteOrder.const T.B).mul (hJ.translate (-1))).mul hd)).sub
    (((EntireOfFiniteOrder.const T.A).mul hJ).mul (hd.translate (-1)))

theorem factor_ne {s : ℂ} (hs : 1 < ‖T.ratio s‖) : factor T s ≠ 0 := by
  intro he
  have h : T.ratio s = 1 := inv_eq_one.mp (sub_eq_zero.mp he).symm
  simp [h] at hs

theorem denominator_ne {s : ℂ} (hs : 1 < ‖T.ratio (s - 1)‖) : denominator T s ≠ 0 :=
  mul_ne_zero (factor_ne T hs) (factor_ne T (hs.trans_le (T.norm_ratio_le (by simp))))

theorem numerator_eq {s : ℂ} (hs : 1 < ‖T.ratio (s - 1)‖) :
    numerator T s = T.M s * denominator T s := by
  have h := factor_ne T hs
  have h' := factor_ne T (s := s) (hs.trans_le (T.norm_ratio_le (by simp)))
  unfold numerator denominator DyadicCone.ThetaData.M
  change _ = (T.E1 s + T.E2 s + T.B * ((factor T (s - 1))⁻¹ * T.J (s - 1)) -
    T.A * ((factor T s)⁻¹ * T.J s)) * _
  field_simp

/-- A finite family with common scaling constant has a single clearing denominator. -/
theorem sum_cleared {ι : Type*} [Fintype ι] (U : ι → D.ThetaData μ) (i₀ : ι)
    (hl : ∀ i, (U i).l = (U i₀).l) (h₁ : ∀ i, EntireOfFiniteOrder (U i).E1)
    (h₂ : ∀ i, EntireOfFiniteOrder (U i).E2)
    (c : ι → ℂ → ℂ) (hc : ∀ i, EntireOfFiniteOrder (c i)) :
    ∃ P Q : ℂ → ℂ, EntireOfFiniteOrder P ∧ EntireOfFiniteOrder Q ∧
      ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → Q s ≠ 0 ∧ P s = (∑ i, c i s * (U i).M s) * Q s := by
  obtain ⟨σ, hσ⟩ := (U i₀).exists_re_gt
  refine ⟨_, _, EntireOfFiniteOrder.sum Finset.univ (fun i s => c i s * numerator (U i) s)
    (fun i _ => (hc i).mul (numerator_order _ (h₁ i) (h₂ i))), denominator_order (U i₀), σ, ?_⟩
  intro s hs
  have hr := (hσ s hs).1
  refine ⟨denominator_ne _ hr, ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : (U i).ratio = (U i₀).ratio := by
    funext w
    rw [DyadicCone.ThetaData.ratio, DyadicCone.ThetaData.ratio, hl i]
  rw [numerator_eq (U i) (by rw [he]; exact hr), mul_assoc]
  simp only [denominator, factor, he]

end Theta
end Langlands.TraceFormula.Ordinary.OutsideRatios
