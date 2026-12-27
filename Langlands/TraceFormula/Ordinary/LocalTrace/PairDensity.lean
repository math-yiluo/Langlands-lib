import Langlands.TraceFormula.Ordinary.LocalTrace.SchwartzPassage
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space

/-! Continuity of a paired density from its diagonal integral. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Filter
open scoped ComplexConjugate InnerProductSpace Topology

namespace Langlands.TraceFormula.Ordinary.LocalTrace

variable {E X : Type*} [AddCommGroup E] [Module ℂ E] [MeasurableSpace X]
  (μ : Measure X) (Φ : E →ₗ[ℂ] (X → ℂ))
  (hm : ∀ f, AEStronglyMeasurable (Φ f) μ)
  (hi : ∀ f, Integrable (fun x => Φ f x * conj (Φ f x)) μ)

include hm hi in
theorem pair_memLp (f : E) : MemLp (Φ f) 2 μ := by
  rw [memLp_two_iff_integrable_sq_norm (hm f)]
  simpa only [Complex.mul_conj, Complex.normSq_eq_norm_sq, RCLike.re_to_complex,
    Complex.ofReal_re] using (hi f).re

/-- The `L²` realization of a family with integrable self-products. -/
def pairL2 : E →ₗ[ℂ] Lp ℂ 2 μ where
  toFun f := (pair_memLp μ Φ hm hi f).toLp (Φ f)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(pair_memLp μ Φ hm hi (f + g)).coeFn_toLp,
      Lp.coeFn_add ((pair_memLp μ Φ hm hi f).toLp (Φ f)) ((pair_memLp μ Φ hm hi g).toLp (Φ g)),
      (pair_memLp μ Φ hm hi f).coeFn_toLp, (pair_memLp μ Φ hm hi g).coeFn_toLp] with x hx ha hf hg
    rw [hx, ha, Pi.add_apply, hf, hg, map_add, Pi.add_apply]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(pair_memLp μ Φ hm hi (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((pair_memLp μ Φ hm hi f).toLp (Φ f)),
      (pair_memLp μ Φ hm hi f).coeFn_toLp] with x hx ha hf
    rw [RingHom.id_apply, hx, ha, Pi.smul_apply, hf, map_smul, Pi.smul_apply]

theorem pairL2_ae (f : E) : (pairL2 μ Φ hm hi f : X → ℂ) =ᵐ[μ] Φ f :=
  (pair_memLp μ Φ hm hi f).coeFn_toLp

theorem pairL2_inner (f g : E) :
    ⟪pairL2 μ Φ hm hi g, pairL2 μ Φ hm hi f⟫_ℂ = ∫ x, Φ f x * conj (Φ g x) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [pairL2_ae μ Φ hm hi f, pairL2_ae μ Φ hm hi g] with x hf hg
  rw [RCLike.inner_apply, hf, hg]

variable [TopologicalSpace E] [IsTopologicalAddGroup E]
  (hc : ContinuousAt (fun f => ∫ x, Φ f x * conj (Φ f x) ∂μ) 0)

include hc in
theorem continuous_pairL2 : Continuous (pairL2 μ Φ hm hi) := by
  have he : (fun f => ‖pairL2 μ Φ hm hi f‖) =
      fun f => Real.sqrt (∫ x, Φ f x * conj (Φ f x) ∂μ).re := by
    funext f
    rw [← pairL2_inner μ Φ hm hi]
    change _ = Real.sqrt (RCLike.re ⟪pairL2 μ Φ hm hi f, pairL2 μ Φ hm hi f⟫_ℂ)
    rw [inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hn : ContinuousAt (fun f => ‖pairL2 μ Φ hm hi f‖) 0 := by
    rw [he]
    exact (Real.continuous_sqrt.comp Complex.continuous_re).continuousAt.comp hc
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  simpa only [ContinuousAt, map_zero, sub_zero, norm_zero] using hn

/-- Pointwise multiplication with conjugation on the second argument. -/
def pairProduct : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  ((ContinuousLinearMap.mul ℝ ℂ).flip.comp Complex.conjCLE.toContinuousLinearMap).flip

include hm hi hc in
theorem ContinuousDensity.of_pair :
    ContinuousDensity μ (fun p : E × E => fun x => Φ p.1 x * conj (Φ p.2 x)) := by
  let A := pairL2 μ Φ hm hi
  have hA : Continuous A := continuous_pairL2 μ Φ hm hi hc
  let B : Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ →L[ℝ] Lp ℂ 1 μ := pairProduct.holderL μ 2 2 1
  have hB : Continuous (fun p : E × E => B (A p.1) (A p.2)) :=
    B.continuous₂.comp₂ (hA.comp continuous_fst) (hA.comp continuous_snd)
  refine ⟨_, hB, ?_⟩
  intro p
  refine (pairProduct.coeFn_holder (r := 1) (A p.1) (A p.2)).trans ?_
  filter_upwards [pairL2_ae μ Φ hm hi p.1, pairL2_ae μ Φ hm hi p.2] with x h₁ h₂
  change pairProduct (pairL2 μ Φ hm hi p.1 x) (pairL2 μ Φ hm hi p.2 x) = _
  rw [h₁, h₂]
  rfl

end Langlands.TraceFormula.Ordinary.LocalTrace
