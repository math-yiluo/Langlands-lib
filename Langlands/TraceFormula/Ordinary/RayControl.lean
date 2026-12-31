import Langlands.TraceFormula.Ordinary.RayDisks
import Langlands.TraceFormula.Ordinary.SectionBlocks
import Langlands.TraceFormula.Ordinary.WeightedCharacter.AnalyticWeightProof

/-! # Polynomial bounds and measurability of weighted ray limits -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

open Filter Metric
open scoped Classical Topology

namespace Langlands.TraceFormula.Ordinary

variable {X Y : Type*} [NormedAddCommGroup Y] {p : X → Y}

theorem PolynomialBound.add {E : Type*} [NormedAddCommGroup E] {f g : X → E}
    (hf : PolynomialBound p f) (hg : PolynomialBound p g) :
    PolynomialBound p (fun x => f x + g x) := by
  obtain ⟨d,c,hc⟩ := hf
  obtain ⟨e,r,hr⟩ := hg
  refine ⟨max d e, |c| + |r|, fun x => ?_⟩
  have hx : 1 ≤ 1 + ‖p x‖ := le_add_of_nonneg_right (norm_nonneg _)
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((hc x).trans (mul_le_mul (le_abs_self _) (pow_le_pow_right₀ hx (le_max_left _ _))
      (by positivity) (abs_nonneg _)))
    ((hr x).trans (mul_le_mul (le_abs_self _) (pow_le_pow_right₀ hx (le_max_right _ _))
      (by positivity) (abs_nonneg _))))

variable [MeasurableSpace X]

/-- The complex extensions supply size estimates. Measurability is only
required of a representative of each real germ, at each fixed argument. -/
structure RayControl (p : X → Y) (f : X → ℝ → ℂ) extends RayDisks p f where
  value : ℝ → X → ℂ
  measurable : ∀ t, Measurable (value t)
  agrees : ∀ x, (fun t => value t x) =ᶠ[𝓝 0] f x

namespace RayControl

variable {f g : X → ℝ → ℂ} (A : RayControl p f) (B : RayControl p g)

def const (p : X → Y) (c : ℂ) : RayControl p (fun _ _ => c) where
  radius _ := 1
  pos _ := one_pos
  inverse := PolynomialBound.const _ _
  extension _ _ := c
  germ _ := EventuallyEq.rfl
  analytic _ := analyticOnNhd_const
  bound _ := ‖c‖
  growth := PolynomialBound.const _ _
  estimate _ _ _ := le_rfl
  value _ _ := c
  measurable _ := measurable_const
  agrees _ := EventuallyEq.rfl

theorem inverse_min :
    PolynomialBound p (fun x => (min (A.radius x) (B.radius x))⁻¹) := by
  apply (A.inverse.add B.inverse).mono
  intro x
  have ha := inv_pos.mpr (A.pos x)
  have hb := inv_pos.mpr (B.pos x)
  rw [Real.norm_of_nonneg (add_pos ha hb).le]
  rcases le_total (A.radius x) (B.radius x) with h|h
  · rw [min_eq_left h, Real.norm_of_nonneg ha.le]
    exact le_add_of_nonneg_right hb.le
  · rw [min_eq_right h, Real.norm_of_nonneg hb.le]
    exact le_add_of_nonneg_left ha.le

def add : RayControl p (fun x t => f x t + g x t) where
  radius x := min (A.radius x) (B.radius x)
  pos x := lt_min (A.pos x) (B.pos x)
  inverse := A.inverse_min B
  extension x z := A.extension x z + B.extension x z
  germ x := (A.germ x).add (B.germ x)
  analytic x z hz :=
    (A.analytic x z (closedBall_subset_closedBall (min_le_left _ _) hz)).add
      (B.analytic x z (closedBall_subset_closedBall (min_le_right _ _) hz))
  bound x := A.bound x + B.bound x
  growth := A.growth.add B.growth
  estimate x z hz := (norm_add_le _ _).trans (add_le_add
    (A.estimate x z (closedBall_subset_closedBall (min_le_left _ _) hz))
    (B.estimate x z (closedBall_subset_closedBall (min_le_right _ _) hz)))
  value t x := A.value t x + B.value t x
  measurable t := (A.measurable t).add (B.measurable t)
  agrees x := (A.agrees x).add (B.agrees x)

def mul : RayControl p (fun x t => f x t * g x t) where
  radius x := min (A.radius x) (B.radius x)
  pos x := lt_min (A.pos x) (B.pos x)
  inverse := A.inverse_min B
  extension x z := A.extension x z * B.extension x z
  germ x := (A.germ x).mul (B.germ x)
  analytic x z hz :=
    (A.analytic x z (closedBall_subset_closedBall (min_le_left _ _) hz)).mul
      (B.analytic x z (closedBall_subset_closedBall (min_le_right _ _) hz))
  bound x := A.bound x * B.bound x
  growth := A.growth.mul B.growth
  estimate x z hz := by
    have ha := A.estimate x z (closedBall_subset_closedBall (min_le_left _ _) hz)
    have hb := B.estimate x z (closedBall_subset_closedBall (min_le_right _ _) hz)
    rw [norm_mul]
    exact mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)
  value t x := A.value t x * B.value t x
  measurable t := (A.measurable t).mul (B.measurable t)
  agrees x := (A.agrees x).mul (B.agrees x)

theorem sum {ι : Type*} (s : Finset ι) (a : ι → X → ℝ → ℂ)
    (ha : ∀ i ∈ s, Nonempty (RayControl p (a i))) :
    Nonempty (RayControl p (fun x t => ∑ i ∈ s, a i x t)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨const p 0⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    obtain ⟨u⟩ := ha i (Finset.mem_insert_self _ _)
    obtain ⟨v⟩ := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
    exact ⟨u.add v⟩

include A in
theorem controlled_limit (n : ℕ) {z : X → ℂ}
    (hz : ∀ x, Tendsto (fun t : ℝ => (t ^ n)⁻¹ • f x t) (𝓝[≠] 0) (𝓝 (z x))) :
    ControlledScalar p z := by
  constructor
  · refine measurable_of_tendsto_metrizable' (f := fun t x => (t ^ n)⁻¹ • A.value t x)
      (𝓝[≠] (0 : ℝ)) (fun t => (A.measurable t).const_smul ((t ^ n)⁻¹))
      (tendsto_pi_nhds.mpr fun x => ?_)
    apply (hz x).congr'
    filter_upwards [(A.agrees x).filter_mono nhdsWithin_le_nhds] with t ht
    exact congrArg ((t ^ n)⁻¹ • ·) ht.symm
  · have he : z = fun x => ((n.factorial : ℝ)⁻¹ : ℂ) * iteratedDeriv n (f x) 0 := by
      funext x
      rw [WeightedCharacter.coefficient_of_tendsto (A.toRayDisks.analyticAt x) n (hz x),
        Complex.real_smul, Complex.ofReal_inv]
    rw [he]
    exact (PolynomialBound.const _ _).mul (A.toRayDisks.derivative_bound n)

end RayControl
end Langlands.TraceFormula.Ordinary
