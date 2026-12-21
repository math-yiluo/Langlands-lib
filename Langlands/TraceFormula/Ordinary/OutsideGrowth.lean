import Langlands.TraceFormula.Ordinary.OutsidePhase
import Langlands.TraceFormula.Ordinary.OutsideProduct
import Mathlib.Analysis.Calculus.Deriv.Star

/-! # Outside coefficients from finite-order partial L-functions -/

noncomputable section
set_option autoImplicit false
open Filter Classical Set Langlands.GMFamily
open scoped Topology ComplexConjugate

namespace Langlands.TraceFormula.Ordinary.OutsideRatios
open OutsideEstimate OutsideSplitting

namespace EntireOfFiniteOrder
variable {P : ℂ → ℂ}

theorem reflect (hp : EntireOfFiniteOrder P) :
    EntireOfFiniteOrder (fun z => conj (P (conj z))) := by
  obtain ⟨C, d, hc, h⟩ := hp.2
  have hd : Differentiable ℂ (fun z => conj (P (conj z))) := by
    intro z
    have h' := (hp.1 (conj z) trivial).differentiableAt.conj_conj
    rw [starRingEnd_self_apply] at h'
    exact h'
  refine ⟨fun z _ => hd.analyticAt z, C, d, hc, fun z => ?_⟩
  simpa only [Complex.norm_conj] using h (conj z)

theorem affine (hp : EntireOfFiniteOrder P) (a b : ℂ) :
    EntireOfFiniteOrder (fun z => P (a + b * z)) := by
  obtain ⟨C, d, hc, h⟩ := hp.2
  refine ⟨fun z _ => (hp.1 _ trivial).comp (analyticAt_const.add
    (analyticAt_const.mul analyticAt_id)), C * (1 + ‖a‖ + ‖b‖) ^ d, d, by positivity, fun z => ?_⟩
  refine (h _).trans (Real.exp_le_exp.mpr ?_)
  rw [mul_assoc, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hc
  apply pow_le_pow_left₀ (by positivity)
  have h' := norm_add_le a (b * z)
  rw [norm_mul] at h'
  nlinarith [norm_nonneg z, norm_nonneg b, mul_nonneg (norm_nonneg a) (norm_nonneg z)]

end EntireOfFiniteOrder

namespace FiniteOrderOn
variable {D : Set ℝ} {f g : ℝ → ℂ}

theorem conjugate (hf : FiniteOrderOn D f) : FiniteOrderOn D (fun x => conj (f x)) := by
  obtain ⟨P, Q, hp, hq, ⟨c, hc⟩, he⟩ := hf
  refine ⟨_, _, hp.reflect, hq.reflect, ⟨conj c, ?_⟩, fun x hx => ?_⟩
  · simpa using hc
  · simp only [Complex.conj_ofReal, he x hx, map_mul]

theorem div (hf : FiniteOrderOn D f) (hg : FiniteOrderOn D g)
    (hD : ∀ᶠ x in 𝓝[≠] (0 : ℝ), x ∈ D) (hn : ∀ x ∈ D, g x ≠ 0) :
    FiniteOrderOn D (fun x => f x / g x) := by
  obtain ⟨A, B, ha, hb, hbn, he⟩ := hf
  obtain ⟨P, Q, hp, hq, hqn, he'⟩ := hg
  obtain ⟨x, ⟨hx, hxB⟩, hxQ⟩ := ((hD.and (hb.eventually_real_ne hbn 0)).and
    (hq.eventually_real_ne hqn 0)).exists
  refine ⟨_, _, ha.mul hq, hb.mul hp, ⟨x, mul_ne_zero hxB ?_⟩, fun y hy => ?_⟩
  · rw [he' x hx]
    exact mul_ne_zero (hn x hx) hxQ
  · rw [he y hy, he' y hy]
    have h := hn y hy
    field_simp

theorem meromorphic (hf : FiniteOrderOn D f) (hD : ∀ x, ∀ᶠ y in 𝓝[≠] x, y ∈ D) :
    MeromorphicOn f univ := by
  obtain ⟨P, Q, hp, hq, hn, he⟩ := hf
  intro x _
  have h₁ : AnalyticAt ℝ (fun t : ℝ => P t) x :=
    ((hp.1 _ trivial).restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt _)
  have h₂ : AnalyticAt ℝ (fun t : ℝ => Q t) x :=
    ((hq.1 _ trivial).restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt _)
  refine (h₁.meromorphicAt.div h₂.meromorphicAt).congr ?_
  filter_upwards [hD x, hq.eventually_real_ne hn x] with y hy hny
  exact (div_eq_iff hny).mpr (he y hy)

end FiniteOrderOn

namespace PartialL

/-- Finite order of the meromorphic continuation. The product relation is
required at analytic points, so the choice of values at poles is irrelevant. -/
def FiniteOrder (F : PartialL) : Prop :=
  ∃ P Q : ℂ → ℂ, EntireOfFiniteOrder P ∧ EntireOfFiniteOrder Q ∧
    (∃ c, Q c ≠ 0) ∧ ∀ z, AnalyticAt ℂ F.value z → P z = F.value z * Q z

variable {F : PartialL}

theorem eventually_domain (F : PartialL) (x : ℝ) : ∀ᶠ y in 𝓝[≠] x, y ∈ F.domain :=
  (F.eventually_good 0 x).and (F.eventually_good 1 x)

theorem FiniteOrder.along (hf : F.FiniteOrder) (s : ℂ) (h : F.domain ⊆ F.good s) :
    FiniteOrderOn F.domain (fun t => F.value (F.line s t)) := by
  obtain ⟨P, Q, hp, hq, ⟨c, hc⟩, he⟩ := hf
  let b := Complex.I * F.scale
  have hb : b ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr F.hs)
  refine ⟨_, _, hp.affine s b, hq.affine s b, ⟨(c - s) / b, ?_⟩,
    fun t ht => he _ (h ht).1⟩
  rw [mul_div_cancel₀ _ hb, add_sub_cancel]
  exact hc

theorem FiniteOrder.ratio (hf : F.FiniteOrder) : FiniteOrderOn F.domain F.ratio :=
  (hf.along 0 inter_subset_left).div (hf.along 1 inter_subset_right)
    (F.eventually_domain 0) (fun _ ht => ht.2.2)

theorem FiniteOrder.opposite (hf : F.FiniteOrder) :
    FiniteOrderOn F.domain (fun t => conj (F.ratio t) / F.ratio t) :=
  hf.ratio.conjugate.div hf.ratio (F.eventually_domain 0) (fun _ ht => (F.analytic_ratio ht).2)

end PartialL

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R P : Finset E} {a : Submodule ℝ E}

/-- Continued coefficient in terms of the analytic representatives of the
rank-one unitary ratios. -/
def partialCoefficient (R : Finset E) (a : Submodule ℝ E) (P : Finset E) (F : E → PartialL) :
    Coefficients a :=
  polynomial R a P (fun β => phaseSlope (1 / 2) (oppositeRatio (partialRatios F) β))

variable [MeasurableSpace E] [BorelSpace E]

theorem extends_partial (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    {F : E → PartialL} (hF : ∀ β ∈ P, (F β).FiniteOrder) :
    Extends R a (fun β => (F β).domain) (raw R a P (partialRatios F))
      (partialCoefficient R a P F) :=
  extends_finiteOrder hR ha hP (regular_partial F)
    (fun β _ => ⟨(F β).open_domain, (F β).dense_domain⟩)
    (fun β hβ => (hF β hβ).opposite.meromorphic (F β).eventually_domain)
    (fun _ _ _ _ => Complex.norm_conj _) (fun β hβ => (hF β hβ).opposite)

/-- At every regular parameter the off-wall limit of the half-shift family
is the value of the continued coefficient. -/
theorem partial_limit (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    {F : E → PartialL} (hF : ∀ β ∈ P, (F β).FiniteOrder)
    {L : Submodule ℝ E} (hL : L ∈ leviSpaces R a)
    {x : ↥(a ⊓ Lᗮ)} (hx : x ∈ regularSet R a (fun β => (F β).domain) L) :
    Tendsto (fun u : a => cM (subsystem R L) a
      (family a (P ∩ subsystem R L) (partialRatios F) x) (innerSL ℝ u))
      (approach (subsystem R L) a) (𝓝 (partialCoefficient R a P F L x)) := by
  rw [← (extends_partial hR ha hP hF L hL).2 hx]
  exact raw_limit hR ha hP (regular_partial F) hL hx

/-- Change of omitted places using only growth and the initial Euler products
of the two partial functions as analytic input. -/
theorem change_finiteOrder {V : Type*} {A : Set V} (T : Finset V) (b : V → E → EulerBlock)
    (F G : E → PartialL) (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hT : (T : Set V) ⊆ A) (hb : ∀ β ∈ P, ∀ v ∈ T, (b v β).scale = (F β).scale)
    (hk : ∀ β ∈ P, (F β).scale = (G β).scale)
    (hF : ∀ β ∈ P, HasEulerProduct A (fun v => b v β) (F β).value)
    (hG : ∀ β ∈ P, HasEulerProduct (A \ (T : Set V)) (fun v => b v β) (G β).value)
    (hf : ∀ β ∈ P, (F β).FiniteOrder) (hg : ∀ β ∈ P, (G β).FiniteOrder)
    {L : Submodule ℝ E} (hL : L ∈ leviSpaces R a) :
    partialCoefficient R a P F L = combine R a (partialCoefficient R a P G)
      (finiteCoefficient T b R a P) L :=
  change_product T b F G hR ha hP hT hb hk hF hG (extends_partial hR ha hP hf)
    (extends_partial hR ha hP hg) hL

end Langlands.TraceFormula.Ordinary.OutsideRatios
