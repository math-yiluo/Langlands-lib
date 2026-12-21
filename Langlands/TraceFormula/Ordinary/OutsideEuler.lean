import Langlands.TraceFormula.Ordinary.OutsideUnitary
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.RealDeriv

/-! # Local estimates for unramified determinant factors -/

noncomputable section
set_option autoImplicit false
open Langlands.GMFamily Filter Classical Polynomial
open scoped Topology ComplexConjugate

namespace Langlands.TraceFormula.Ordinary.OutsideRatios
open OutsideEstimate

/-- The denominator polynomial for one weight space at a finite place.
The scale converts the root coordinate to the imaginary twist. -/
structure EulerBlock where
  q : ℝ
  hq : 1 < q
  scale : ℝ
  hs : scale ≠ 0
  poly : ℂ[X]
  h0 : poly.eval 0 = 1

namespace EulerBlock

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def ofMatrix (q k : ℝ) (hq : 1 < q) (hk : k ≠ 0) (A : Matrix ι ι ℂ) : EulerBlock :=
  ⟨q, hq, k, hk, A.charpolyRev, Matrix.eval_charpolyRev⟩

theorem eval_ofMatrix (q k : ℝ) (hq : 1 < q) (hk : k ≠ 0) (A : Matrix ι ι ℂ) (z : ℂ) :
    (ofMatrix q k hq hk A).poly.eval z = (1 - z • A).det := by
  change A.charpolyRev.eval z = _
  rw [Matrix.charpolyRev, ← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h] <;> exact mul_comm _ _

variable (B : EulerBlock)

def frequency : ℝ := -B.scale * Real.log B.q

theorem frequency_ne : B.frequency ≠ 0 := mul_ne_zero (neg_ne_zero.mpr B.hs)
  (Real.log_pos B.hq).ne'

/-- The value of the unramified twist at `s + i * scale * t`. -/
def argument (s : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-s * (Real.log B.q : ℂ) + (t : ℂ) * (B.frequency * Complex.I))

theorem argument_eq (s : ℂ) (t : ℝ) : B.argument s t =
    Complex.exp (-(s + Complex.I * B.scale * t) * (Real.log B.q : ℂ)) := by
  unfold argument frequency
  congr 1
  simp only [Complex.ofReal_mul, Complex.ofReal_neg]
  ring

def denominator (s : ℂ) (t : ℝ) := B.poly.eval (B.argument s t)

/-- Local Euler factor of the twisted block. -/
def factor (s : ℂ) (t : ℝ) : ℂ := (B.denominator s t)⁻¹

/-- Local normalizing ratio on the axis. -/
def ratio (t : ℝ) : ℂ := B.factor 0 t / B.factor 1 t

theorem ratio_eq (t : ℝ) : B.ratio t = B.denominator 1 t / B.denominator 0 t := by
  simp [ratio, factor, div_eq_mul_inv, mul_comm]

def domain : Set ℝ := {t | B.denominator 0 t ≠ 0} ∩ {t | B.denominator 1 t ≠ 0}

theorem analytic_denominator (s : ℂ) (t : ℝ) : AnalyticAt ℝ (B.denominator s) t := by
  have hz : AnalyticAt ℝ (B.argument s) t := by
    have h : AnalyticAt ℝ (fun u : ℝ => -s * (Real.log B.q : ℂ) +
        (u : ℂ) * (B.frequency * Complex.I)) t :=
      analyticAt_const.add ((Complex.ofRealCLM.analyticAt _).mul analyticAt_const)
    exact (analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp h
  exact hz.aeval_polynomial B.poly

theorem argument_tendsto (s : ℂ) (t : ℝ) :
    Tendsto (B.argument s) (𝓝[≠] t) (𝓝[≠] B.argument s t) := by
  have h := ((((hasDerivAt_id t).ofReal_comp).mul_const
    ((B.frequency : ℂ) * Complex.I)).const_add (-s * (Real.log B.q : ℂ))).cexp
  exact h.tendsto_nhdsNE (mul_ne_zero (Complex.exp_ne_zero _)
    (mul_ne_zero (by simp) (mul_ne_zero (Complex.ofReal_ne_zero.mpr B.frequency_ne)
      Complex.I_ne_zero)))

/-- Each shifted determinant has isolated zeros on the real axis. -/
theorem eventually_nonzero (s : ℂ) (t : ℝ) : ∀ᶠ u in 𝓝[≠] t, B.denominator s u ≠ 0 := by
  have h : ∀ᶠ z in 𝓝[≠] B.argument s t, B.poly.eval z ≠ 0 := by
    by_contra! he
    have ha : AnalyticOnNhd ℂ (fun z => B.poly.eval z) Set.univ :=
      AnalyticOnNhd.eval_polynomial _
    have hz := ha.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ _) he (Set.mem_univ 0)
    exact one_ne_zero (B.h0.symm.trans hz)
  exact (B.argument_tendsto s t).eventually h

theorem open_domain : IsOpen B.domain := by
  have h (s : ℂ) : Continuous (B.denominator s) := continuous_iff_continuousAt.mpr
    fun t => (B.analytic_denominator s t).continuousAt
  exact (isOpen_ne_fun (h 0) continuous_const).inter (isOpen_ne_fun (h 1) continuous_const)

theorem dense_domain : Dense B.domain := by
  intro t
  rw [mem_closure_iff_frequently]
  have h : ∀ᶠ u in 𝓝[≠] t, u ∈ B.domain :=
    (B.eventually_nonzero 0 t).and (B.eventually_nonzero 1 t)
  exact h.frequently.filter_mono nhdsWithin_le_nhds

theorem analytic_ratio {t : ℝ} (ht : t ∈ B.domain) : AnalyticAt ℝ B.ratio t ∧ B.ratio t ≠ 0 := by
  rw [show B.ratio = fun x => B.denominator 1 x / B.denominator 0 x from funext B.ratio_eq]
  exact ⟨(B.analytic_denominator 1 t).div (B.analytic_denominator 0 t) ht.1,
    div_ne_zero ht.2 ht.1⟩

theorem periodic_ratio : Function.Periodic B.ratio (2 * Real.pi / B.frequency) := by
  intro t
  have he (s : ℂ) : B.argument s (t + 2 * Real.pi / B.frequency) = B.argument s t := by
    unfold argument
    rw [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
      add_mul, ← mul_assoc (_ / _) (B.frequency : ℂ) Complex.I,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr B.frequency_ne), ← add_assoc]
    exact Complex.exp_periodic _
  simp only [ratio_eq, denominator, he]

theorem meromorphic_quotient : MeromorphicOn (fun t => conj (B.ratio t) / B.ratio t) Set.univ := by
  intro t _
  have h (s : ℂ) : AnalyticAt ℝ (fun u => conj (B.denominator s u)) t :=
    (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp (B.analytic_denominator s t)
  simp only [ratio_eq, map_div₀]
  exact ((h 1).meromorphicAt.div (h 0).meromorphicAt).div
    ((B.analytic_denominator 1 t).meromorphicAt.div (B.analytic_denominator 0 t).meromorphicAt)

end EulerBlock

variable {E : Type*} {P : Finset E} {D : E → Set ℝ}

/-- Paired local factors when the opposite determinant gives the complex
conjugate normalizing ratio on the imaginary axis. -/
def unramified (B : E → EulerBlock) : Factors E :=
  ⟨fun β => (B β).ratio, fun β t => conj ((B β).ratio t)⟩

theorem regular_unramified {B : E → EulerBlock} (h : ∀ β ∈ P, D β ⊆ (B β).domain) :
    Regular P D (unramified B) := by
  intro β hβ t ht
  obtain ⟨ha, hn⟩ := (B β).analytic_ratio (h β hβ ht)
  exact ⟨ha.differentiableAt, hn,
    ((Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp ha).differentiableAt,
    (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hn⟩

theorem unramified_slope {B : E → EulerBlock} (h : ∀ β ∈ P, D β ⊆ (B β).domain)
    (hD : ∀ β ∈ P, IsOpen (D β) ∧ Dense (D β)) :
    SlopeEstimate P D (localSlope (unramified B))
      (fun β => phaseSlope (1 / 2) (oppositeRatio (unramified B) β)) := by
  apply localSlope_periodic (regular_unramified h) hD
  · exact fun β _ => (B β).meromorphic_quotient
  · exact fun β _ t _ => Complex.norm_conj _
  intro β _
  refine ⟨2 * Real.pi / (B β).frequency,
    div_ne_zero (by positivity) (B β).frequency_ne, fun t => ?_⟩
  simp only [oppositeRatio, unramified, Pi.div_apply, (B β).periodic_ratio t]

variable {V : Type*} (T : Finset V) (B : V → E → EulerBlock)

/-- Simultaneous regular parameters for all places in a finite set. -/
def finiteDomain (β : E) : Set ℝ := {t | ∀ v ∈ T, t ∈ (B v β).domain}

theorem finiteDomain_open_dense (β : E) :
    IsOpen (finiteDomain T B β) ∧ Dense (finiteDomain T B β) := by
  induction T using Finset.induction_on with
  | empty =>
    have h : finiteDomain ∅ B β = Set.univ := by ext; simp [finiteDomain]
    rw [h]
    exact ⟨isOpen_univ, dense_univ⟩
  | @insert v T _ ih =>
    have h : finiteDomain (insert v T) B β = (B v β).domain ∩ finiteDomain T B β := by
      ext
      simp [finiteDomain]
    rw [h]
    exact ⟨(B v β).open_domain.inter ih.1,
      (B v β).dense_domain.inter_of_isOpen_left ih.2 (B v β).open_domain⟩

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {R : Finset E} {a : Submodule ℝ E}

theorem extends_unramified (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (B : E → EulerBlock) :
    Extends R a (fun β => (B β).domain) (raw R a P (unramified B))
      (polynomial R a P (fun β => phaseSlope (1 / 2) (oppositeRatio (unramified B) β))) :=
  extends_raw hR ha hP (unramified_slope (fun _ _ => Set.Subset.rfl)
    (fun β _ => ⟨(B β).open_domain, (B β).dense_domain⟩))

variable {D' : E → Set ℝ} {p q : Coefficients a}

theorem Extends.restrict (hp : Extends R a D p q) (h : ∀ β, D' β ⊆ D β) :
    Extends R a D' p q := by
  intro L hL
  refine ⟨(hp L hL).1, (hp L hL).2.mono ?_⟩
  exact fun _ hx β hβ hn hm => h β (hx β hβ hn hm)

/-- The continued coefficient of the determinant factors at the added places. -/
def finiteCoefficient (R : Finset E) (a : Submodule ℝ E) (P : Finset E) : Coefficients a :=
  continuation R a (finiteDomain T B) (raw R a P (Factors.prod T (fun v => unramified (B v))))

theorem extends_finite (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a) :
    Extends R a (finiteDomain T B) (raw R a P (Factors.prod T (fun v => unramified (B v))))
      (finiteCoefficient T B R a P) := by
  refine extends_prod hR ha hP (fun β _ => finiteDomain_open_dense T B β) ?_ ?_
  · exact fun v hv => regular_unramified fun _ _ _ ht => ht v hv
  · exact fun v hv => ⟨_, (extends_unramified hR ha hP (B v)).restrict
      (fun _ _ ht => ht v hv)⟩

/-- The original and enlarged outside sets may have different regular domains.
The coefficient of the added places has no estimate hypothesis. -/
theorem change_unramified (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hD : ∀ β ∈ R, IsOpen (D β) ∧ Dense (D β))
    (hD' : ∀ β ∈ R, IsOpen (D' β) ∧ Dense (D' β))
    {r : Factors E} (hr : Regular P D r) (hp : Extends R a D (raw R a P r) p)
    (hq : Extends R a D'
      (raw R a P (r.remove (Factors.prod T (fun v => unramified (B v))))) q)
    {L : Submodule ℝ E} (hL : L ∈ leviSpaces R a) :
    p L = combine R a q (finiteCoefficient T B R a P) L := by
  let A := fun β => (D β ∩ D' β) ∩ finiteDomain T B β
  have hA (β) (hβ : β ∈ R) : IsOpen (A β) ∧ Dense (A β) := by
    obtain ⟨ho, hd⟩ := hD β hβ
    obtain ⟨ho', hd'⟩ := hD' β hβ
    obtain ⟨hu, he⟩ := finiteDomain_open_dense T B β
    exact ⟨(ho.inter ho').inter hu,
      (hd.inter_of_isOpen_left hd' ho).inter_of_isOpen_right he hu⟩
  have hp' := hp.restrict (D' := A) (fun _ _ ht => ht.1.1)
  have hq' := hq.restrict (D' := A) (fun _ _ ht => ht.1.2)
  have hf := (extends_finite T B hR ha hP).restrict (D' := A) (fun _ _ ht => ht.2)
  have h := change (b := fun v => unramified (B v)) (T := T) (r := r) hR ha hP hA
    (fun β hβ t ht => hr β hβ t ht.1.1)
    (fun v hv => regular_unramified fun _ _ _ ht => ht.2 v hv)
    (fun v hv => ⟨_, (extends_unramified hR ha hP (B v)).restrict (fun _ _ ht => ht.2 v hv)⟩)
    hq' hL
  rw [continuation_eq hA _ (hp' L hL).1.1.continuous (hp' L hL).2] at h
  refine h.trans ?_
  funext x
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun W hW => ?_
  obtain ⟨hc, he⟩ := hf W (subsystem_levi hR ha hL hW).1
  unfold values
  rw [continuation_eq hA _ hc.1.continuous he]

end Langlands.TraceFormula.Ordinary.OutsideRatios
