import Langlands.TraceFormula.Ordinary.OutsideDepletion
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Opposite partial normalizing factors by reflection -/

noncomputable section
set_option autoImplicit false
open Filter Classical Langlands.GMFamily
open scoped Topology ComplexConjugate Matrix

namespace Langlands.TraceFormula.Ordinary.OutsideRatios
open OutsideEstimate OutsideSplitting

namespace EulerBlock

/-- The same place with opposite twist and conjugate denominator polynomial. -/
def Opposite (B C : EulerBlock) : Prop :=
  C.q = B.q ∧ C.scale = -B.scale ∧ ∀ z : ℂ, C.poly.eval (conj z) = conj (B.poly.eval z)

variable {B C : EulerBlock}

theorem Opposite.argument (h : B.Opposite C) (s : ℂ) (t : ℝ) :
    C.argument (conj s) t = conj (B.argument s t) := by
  rw [argument_eq, argument_eq, ← Complex.exp_conj]
  simp [h.1, h.2.1]

theorem Opposite.factor (h : B.Opposite C) (s : ℂ) (t : ℝ) :
    C.factor (conj s) t = conj (B.factor s t) := by
  simp only [EulerBlock.factor, denominator, h.argument, h.2.2, map_inv₀]

theorem Opposite.ratio (h : B.Opposite C) (t : ℝ) : C.ratio t = conj (B.ratio t) := by
  unfold EulerBlock.ratio
  rw [map_div₀, ← h.factor, ← h.factor, map_zero, map_one]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A D : Matrix ι ι ℂ}

private theorem det_similar (h : IsConj A D) (z : ℂ) :
    (1 - z • D).det = (1 - z • A).det := by
  obtain ⟨U, hU⟩ := h
  change (U : Matrix ι ι ℂ) * A = D * U at hU
  have he : (U : Matrix ι ι ℂ) * (1 - z • A) = (1 - z • D) * U := by
    rw [mul_sub, sub_mul, mul_one, one_mul, Matrix.mul_smul, Matrix.smul_mul, hU]
  have hd := congrArg Matrix.det he
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm _ (Matrix.det (U : Matrix ι ι ℂ))] at hd
  exact mul_left_cancel₀ ((Matrix.isUnit_iff_isUnit_det _).mp U.isUnit).ne_zero hd.symm

theorem opposite_of_conjTranspose (q k : ℝ) (hq : 1 < q) (hk : k ≠ 0)
    (h : IsConj Aᴴ D) :
    (ofMatrix q k hq hk A).Opposite (ofMatrix q (-k) hq (neg_ne_zero.mpr hk) D) := by
  refine ⟨rfl, rfl, fun z => ?_⟩
  rw [eval_ofMatrix, eval_ofMatrix, det_similar h]
  refine Eq.trans (congrArg Matrix.det ?_) (Matrix.det_conjTranspose (1 - z • A))
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul]
  rfl

/-- The contragredient block can be given in any basis. The hypothesis on
`A` encodes conjugacy of the inverse and adjoint, allowing nonunitary `A`. -/
theorem opposite_of_dual (q k : ℝ) (hq : 1 < q) (hk : k ≠ 0)
    (hu : IsConj Aᴴ A⁻¹) (hd : IsConj (A⁻¹)ᵀ D) :
    (ofMatrix q k hq hk A).Opposite (ofMatrix q (-k) hq (neg_ne_zero.mpr hk) D) := by
  refine ⟨rfl, rfl, fun z => ?_⟩
  have he : (1 - conj z • (A⁻¹)ᵀ).det = (1 - conj z • A⁻¹).det := by
    refine Eq.trans (congrArg Matrix.det ?_) (Matrix.det_transpose (1 - conj z • A⁻¹))
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul]
  rw [eval_ofMatrix, det_similar hd, he, ← eval_ofMatrix q (-k) hq (neg_ne_zero.mpr hk)]
  exact (opposite_of_conjTranspose q k hq hk hu).2.2 z

end EulerBlock

namespace PartialL

private theorem analytic_reflect {f : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ f (conj z)) :
    AnalyticAt ℂ (fun w => conj (f (conj w))) z := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt] at h ⊢
  filter_upwards [(Complex.continuous_conj.tendsto z).eventually h] with w hw
  have hd := hw.conj_conj
  rw [starRingEnd_self_apply] at hd
  exact hd

/-- Reflection in the real axis, with the opposite root coordinate. -/
def reflect (F : PartialL) : PartialL where
  scale := -F.scale
  hs := neg_ne_zero.mpr F.hs
  value z := conj (F.value (conj z))
  mero := by
    intro z _
    obtain ⟨n, hn⟩ := F.mero (conj z) trivial
    refine ⟨n, ?_⟩
    simpa only [smul_eq_mul, map_mul, map_pow, map_sub, starRingEnd_self_apply] using
      analytic_reflect hn
  nontrivial := by
    have ht : Tendsto (conj : ℂ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := ({0} : Set ℂ)ᶜ)
          (Complex.continuous_conj.tendsto 0)
      · filter_upwards [self_mem_nhdsWithin] with w hw
        simpa using hw
    refine ⟨0, ?_⟩
    filter_upwards [ht.eventually (F.eventually_ne 0)] with w hw
    simpa using hw

variable (F : PartialL)

theorem reflect_line (s : ℂ) (t : ℝ) : conj (F.reflect.line s t) = F.line (conj s) t := by
  simp [line, reflect]

theorem reflect_ratio (t : ℝ) : F.reflect.ratio t = conj (F.ratio t) := by
  unfold ratio
  change conj (F.value (conj _)) / conj (F.value (conj _)) = _
  rw [F.reflect_line, F.reflect_line, map_zero, map_one, map_div₀]

theorem mem_reflect_domain {t : ℝ} (ht : t ∈ F.domain) : t ∈ F.reflect.domain := by
  have he (s : ℂ) (hs : conj s = s) (h : t ∈ F.good s) : t ∈ F.reflect.good s := by
    have hl := (F.reflect_line s t).trans (by rw [hs])
    constructor
    · apply analytic_reflect
      rw [hl]
      exact h.1
    · change conj (F.value (conj (F.reflect.line s t))) ≠ 0
      rw [hl]
      simpa using h.2
  exact ⟨he _ (map_zero _) ht.1, he _ (map_one _) ht.2⟩

end PartialL

variable {V : Type*} {A : Set V} {B C : V → EulerBlock} {F G : PartialL}

theorem HasEulerProduct.reflect (hf : HasEulerProduct A B F.value)
    (h : ∀ v ∈ A, (B v).Opposite (C v)) : HasEulerProduct A C F.reflect.value := by
  obtain ⟨σ, hσ⟩ := hf
  refine ⟨σ, fun z hz => ?_⟩
  obtain ⟨hp, hn⟩ := hσ (conj z) hz
  refine ⟨(hp.map (starRingEnd ℂ) Complex.continuous_conj).congr_fun fun v => ?_, ?_⟩
  · by_cases hv : v ∈ A
    · simp [hv, ← (h v hv).factor]
    · simp [hv]
  · simpa [PartialL.reflect] using hn

/-- Independent meromorphic continuations of the two Euler products give
conjugate ratios on their joint regular domain. -/
theorem HasEulerProduct.opposite_ratio (hf : HasEulerProduct A B F.value)
    (hg : HasEulerProduct A C G.value) (h : ∀ v ∈ A, (B v).Opposite (C v))
    (hk : G.scale = -F.scale) {t : ℝ} (ht : t ∈ F.domain ∩ G.domain) :
    G.ratio t = conj (F.ratio t) :=
  (hg.ratio_eq (hf.reflect h) hk ⟨ht.2, F.mem_reflect_domain ht.1⟩).trans (F.reflect_ratio t)

variable {E : Type*} {R P : Finset E} {f g : E → PartialL}

/-- The negative factor is taken from its own partial function. Both signs
use the coordinate positive in the reference chamber. -/
def pairedRatios (f g : E → PartialL) : Factors E :=
  ⟨fun β => (f β).ratio, fun β => (g β).ratio⟩

def jointDomain (f g : E → PartialL) (β : E) := (f β).domain ∩ (g β).domain

theorem regular_paired (f g : E → PartialL) :
    Regular P (jointDomain f g) (pairedRatios f g) := by
  intro β _ t ht
  obtain ⟨hf, hn⟩ := (f β).analytic_ratio ht.1
  obtain ⟨hg, hm⟩ := (g β).analytic_ratio ht.2
  exact ⟨hf.differentiableAt, hn, hg.differentiableAt, hm⟩

/-- The two partial functions continue Euler products with opposite blocks
at all included places and opposite scales. -/
def PairedProducts (A : Set V) (b c : V → E → EulerBlock) (P : Finset E)
    (f g : E → PartialL) : Prop :=
  ∀ β ∈ P, HasEulerProduct A (fun v => b v β) (f β).value ∧
    HasEulerProduct A (fun v => c v β) (g β).value ∧
    (∀ v ∈ A, (b v β).Opposite (c v β)) ∧ (g β).scale = -(f β).scale

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {a L : Submodule ℝ E} {b c : V → E → EulerBlock}

theorem PairedProducts.extends_paired (h : PairedProducts A b c P f g)
    (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hf : ∀ β ∈ P, (f β).FiniteOrder) :
    Extends R a (jointDomain f g) (raw R a P (pairedRatios f g)) (partialCoefficient R a P f) := by
  intro L hL
  obtain ⟨he, heq⟩ := extends_partial hR ha hP hf L hL
  refine ⟨he, Set.EqOn.trans (raw_congr (s := partialRatios f) hP
    ((mem_leviSpaces_iff hR ha L).mp hL).1
    (fun β _ => (f β).open_domain.inter (g β).open_domain) ?_) ?_⟩
  · intro β hβ t ht
    obtain ⟨hp, hq, ho, hk⟩ := h β hβ
    exact ⟨rfl, hp.opposite_ratio hq ho hk ht⟩
  · exact fun _ hx => heq (fun β hβ hn hu => (hx β hβ hn hu).1)

/-- The chamber limit uses both independently continued signs. Growth of
the positive partial functions suffices for the continuation. -/
theorem PairedProducts.limit (h : PairedProducts A b c P f g)
    (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hf : ∀ β ∈ P, (f β).FiniteOrder) (hL : L ∈ leviSpaces R a)
    {x : ↥(a ⊓ Lᗮ)} (hx : x ∈ regularSet R a (jointDomain f g) L) :
    Tendsto (fun u : a => cM (subsystem R L) a
      (family a (P ∩ subsystem R L) (pairedRatios f g) x) (innerSL ℝ u))
      (approach (subsystem R L) a) (𝓝 (partialCoefficient R a P f L x)) := by
  rw [← (h.extends_paired hR ha hP hf L hL).2 hx]
  exact raw_limit hR ha hP (regular_paired f g) hL hx

end Langlands.TraceFormula.Ordinary.OutsideRatios
