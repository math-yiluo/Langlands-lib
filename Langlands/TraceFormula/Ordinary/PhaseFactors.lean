import Langlands.TraceFormula.Ordinary.PhaseRay
import Langlands.TraceFormula.Ordinary.NormalizedRay

/-! # From rank-one phases to normalized shifts along a chamber ray -/

noncomputable section
set_option autoImplicit false

open Langlands.GMFamily Filter MeasureTheory
open scoped Classical Topology

namespace Langlands.TraceFormula.Ordinary

variable {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y] {p : X → Y}
  {s : Set X}

theorem PhaseRay.onSet {f : X → ℝ → ℂ} (hf : PhaseRay p f) (hs : MeasurableSet s) :
    PhaseRay p (fun x t => if x ∈ s then f x t else 1) := by
  let g : X → ℝ → ℂ := fun x t => if x ∈ s then f x t else 0
  let h : X → ℝ → ℂ := fun x _ => if x ∈ s then 0 else 1
  have hg : RayControl p g := hf.1.some.cut hs
    (by intro x hx; simp [g, hx]) (by intro x hx; simp [g, hx]; rfl)
  have hh : RayControl p h := (RayControl.const p 1).cut hs.compl
    (by intro x hx; change x ∉ s at hx; simp [h, hx])
    (by intro x hx; simp at hx; simp [h, hx]; rfl)
  refine ⟨?_, fun x => by by_cases hx : x ∈ s <;> simp [hx, hf.2]⟩
  have he : (fun x t => if x ∈ s then f x t else 1) = fun x t => g x t + h x t := by
    funext x t
    by_cases hx : x ∈ s <;> simp [g, h, hx]
  rw [he]
  exact ⟨hg.add hh⟩

namespace ChamberSplitting

open OutsideRatios OutsideSplitting WeightedCharacter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P R : Finset E} {a U : Submodule ℝ E}
  {q : Factors E} {u : X → E}

/-- At each retained center both factors are regular. Their quotient agrees
locally, up to a nonzero scalar, with a phase controlled on every affine ray. -/
def PhaseFactors (p : X → Y) (s : Set X) (a : Submodule ℝ E) (P : Finset E)
    (q : Factors E) (u : X → E) : Prop :=
  ∀ α ∈ P, ∃ g : ℝ → ℂ,
    (∀ d : ℝ, PhaseRay p (fun x t => g (coord a (u x) α + t * d))) ∧
    ∀ x ∈ s, let b := coord a (u x) α
             AnalyticAt ℝ (q.pos α) b ∧ q.pos α b ≠ 0 ∧
             AnalyticAt ℝ (q.neg α) b ∧ q.neg α b ≠ 0 ∧
             ∃ c : ℂ, c ≠ 0 ∧ ∀ᶠ v in 𝓝 b, q.neg α v / q.pos α v = c * g v

namespace PhaseFactors

variable (h : PhaseFactors p s a P q u)

private theorem regular_shift {f : ℝ → ℂ} {b : ℝ} (hf : AnalyticAt ℝ f b) (hb : f b ≠ 0) :
    AnalyticAt ℝ (shift f b) 0 ∧ shift f b 0 = 1 := by
  have ht : AnalyticAt ℝ (fun t : ℝ => b + t) 0 := analyticAt_const.add analyticAt_id
  exact ⟨analyticAt_const.mul (hf.comp_of_eq ht (add_zero _)), by simp [shift, hb]⟩

include h in
def shifts (x : X) : ShiftRatios P where
  pos α := if x ∈ s then shift (q.pos α) (coord a (u x) α) else fun _ => 1
  neg α := if x ∈ s then shift (q.neg α) (coord a (u x) α) else fun _ => 1
  regular α hα := by
    by_cases hx : x ∈ s
    · obtain ⟨_, _, hr⟩ := h α hα
      obtain ⟨hp, hp', hn, hn', _⟩ := hr x hx
      rw [ite_eq_left hx, ite_eq_left hx]
      exact ⟨(regular_shift hp hp').1, (regular_shift hp hp').2, regular_shift hn hn'⟩
    · simp [hx, analyticAt_const]

theorem fixed (x : X) (hx : x ∈ s) :
    (h.shifts x).fixed a = fixedRatios a P q (u x) := by
  simp only [ShiftRatios.fixed, ShiftRatios.density, shifts, ite_eq_left hx, fixedRatios, half]

private theorem cancel_scalar {f g z : ℝ → ℂ} {b c : ℝ} {w : ℂ} (hw : w ≠ 0)
    (he : ∀ᶠ v in 𝓝 b, f v / g v = w * z v) :
    ∀ᶠ t : ℝ in 𝓝 0, (z (b + 0 * c))⁻¹ * z (b + t * c) =
      shift f b (t * c) / shift g b (t * c) := by
  have ht : Tendsto (fun t : ℝ => b + t * c) (𝓝 0) (𝓝 b) := by
    have hc : Continuous (fun t : ℝ => b + t * c) := by fun_prop
    simpa only [zero_mul, add_zero] using hc.tendsto 0
  filter_upwards [ht.eventually he] with t ht
  rw [zero_mul, add_zero, shift, shift, mul_div_mul_comm, ← inv_div', he.self_of_nhds, ht,
    mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ hw]

def rayFactors (hs : MeasurableSet s) (hP : P ∈ parabolics R a) (r : ChamberRay R U)
    (h : PhaseFactors p s a P q u) : RayFactors p a r where
  base := P
  valid := hP
  shifts := h.shifts
  quotient α hα := by
    obtain ⟨g, hg, he⟩ := h α hα
    let d := extendParam U a r.dir (restrictedRoot a α) / 2
    have hf := (hg d).onSet hs
    refine ⟨_, hf.1, hf.2, fun x => ?_⟩
    by_cases hx : x ∈ s
    · obtain ⟨_, _, _, _, w, hw, hw'⟩ := he x hx
      filter_upwards [cancel_scalar (c := d) hw hw'] with t ht
      have hd : extendParam U a (t • r.dir) (restrictedRoot a α) / 2 = t * d := by
        rw [← coe_extendParamL, map_smul, smul_apply, smul_eq_mul,
          mul_div_assoc, coe_extendParamL]
      simpa only [shifts, ite_eq_left hx, hd] using ht
    · filter_upwards with t
      simp [shifts, hx]

include h in
theorem controlled (hs : MeasurableSet s) (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hP : P ∈ parabolics R a) (hU : U ∈ leviSpaces R a) (r : ChamberRay R U)
    {c : X → Family a} (hc : ∀ x, IsFamily R a (c x)) (hz : ∀ x ∉ s, c x = 0)
    (he : ∀ Q ∈ parabolics R a, ∃ A : FiniteRatio p, ∀ x ∈ s,
      (fun t : ℝ => c x Q (extendParam U a (t • r.dir))) =ᶠ[𝓝 0]
        fun t : ℝ => fixedRatios a P q (u x) Q (extendParam U a (t • r.dir)) * A.entry x t) :
    ControlledScalar p (fun x => inducedValue R a (c x) U) := by
  refine (h.rayFactors hs hP r).controlled hR ha hU hs hc hz ?_
  intro Q hQ
  obtain ⟨A, hA⟩ := he Q hQ
  refine ⟨A, fun x hx => ?_⟩
  simpa only [rayFactors, h.fixed x hx] using hA x hx

end PhaseFactors
end ChamberSplitting
end Langlands.TraceFormula.Ordinary
