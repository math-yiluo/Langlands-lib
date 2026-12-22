import Langlands.TraceFormula.TwistedDiscrete.NormOneFrame
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Displacement of a smooth coefficient eigenrow -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

open CategoryTheory AlgebraicGeometry Filter
open scoped Topology CategoryTheory.MonObj InnerProductSpace Manifold ContDiff Matrix.Norms.Operator
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints Langlands.Geometry.Manifold

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

section Estimate

private theorem local_quadratic {f : ℝ → ℝ} {R : ℝ} (hf : Differentiable ℝ f)
    (hd : DifferentiableAt ℝ (deriv f) 0) (hmax : ∀ t, f t ≤ f 0)
    (hl : 0 < deriv (deriv f) 0 + R) :
    ∀ᶠ t in 𝓝 (0 : ℝ), f 0 ≤ f t + R / 2 * t ^ 2 := by
  have hm : IsLocalMax f 0 := Eventually.of_forall hmax
  let g (t : ℝ) := f t + R / 2 * t ^ 2
  have hg (t : ℝ) : HasDerivAt g (deriv f t + R * t) t := by
    have hd := (hf t).hasDerivAt.add (((hasDerivAt_id' t).pow 2).const_mul (R / 2))
    convert hd using 1
    push_cast
    ring
  have he : deriv g = fun t => deriv f t + R * t := funext fun t => (hg t).deriv
  have h2 : 0 < deriv (deriv g) 0 := by
    rw [he]
    change 0 < deriv (deriv f + (fun t => R * t)) 0
    rw [(hd.hasDerivAt.add ((hasDerivAt_id' (0 : ℝ)).const_mul R)).deriv, mul_one]
    exact hl
  have h0 : deriv g 0 = 0 := by rw [(hg 0).deriv, hm.deriv_eq_zero, mul_zero, add_zero]
  have hmin : IsLocalMin g 0 := isLocalMin_of_deriv_deriv_pos h2 h0 (hg 0).continuousAt
  have h : ∀ᶠ t in 𝓝 (0 : ℝ), g 0 ≤ g t := hmin
  simpa only [g, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] using h

variable {H E : Type*} [Group H] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ρ : Representation ℂ H E}

/-- Displacement of a fixed vector is subadditive under products of isometries. -/
theorem norm_move_mul_le (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) (x : E) (g h : H) :
    ‖ρ (g * h) x - x‖ ≤ ‖ρ g x - x‖ + ‖ρ h x - x‖ := by
  rw [map_mul, Module.End.mul_apply, add_comm]
  have h := dist_triangle (ρ g (ρ h x)) (ρ g x) x
  simp only [dist_eq_norm] at h
  refine h.trans ?_
  rw [← map_sub, hρ]

private theorem subdivide (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) (x : E) (c : ℝ → H)
    (hc0 : c 0 = 1) (ha : ∀ t u, c (t + u) = c t * c u) (B : ℝ)
    (hl : ∀ᶠ t in 𝓝 (0 : ℝ), ‖ρ (c t) x - x‖ ≤ B * |t|) (t : ℝ) :
    ‖ρ (c t) x - x‖ ≤ B * |t| := by
  obtain ⟨n, hn, he⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((tendsto_const_div_atTop_nhds_zero_nat t).eventually hl)).exists
  let u := t / (n : ℝ)
  have hb (m : ℕ) : ‖ρ (c (m * u)) x - x‖ ≤ (m : ℝ) * (B * |u|) := by
    induction m with
    | zero => simp [hc0]
    | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ha, add_mul, one_mul]
      exact (norm_move_mul_le hρ x _ _).trans (add_le_add ih he)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hu : (n : ℝ) * u = t := mul_div_cancel₀ t hn'.ne'
  have h := hb n
  rw [hu, mul_left_comm, show (n : ℝ) * |u| = |t| by rw [← hu, abs_mul, abs_of_pos hn']] at h
  exact h

end Estimate

private theorem tangent_comp {B H : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [Group H] [TopologicalSpace H] [ChartedSpace B H] (p : H →* H)
    (hp : ContMDiff 𝓘(ℝ, B) 𝓘(ℝ, B) ∞ p) {c : ℝ → H}
    (hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, B) ∞ c) (hc0 : c 0 = 1) {Y : B}
    (he : (mfderiv 𝓘(ℝ) 𝓘(ℝ, B) c 0 (1 : ℝ) : B) = Y) :
    (mfderiv 𝓘(ℝ) 𝓘(ℝ, B) (p ∘ c) 0 (1 : ℝ) : B) = mfderiv 𝓘(ℝ, B) 𝓘(ℝ, B) p 1 Y := by
  subst Y
  exact mfderiv_comp_apply_of_eq (0 : ℝ) (hp.mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp)) hc0 (1 : ℝ)

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {X : Fin n → smoothModel F d}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ρ : Representation ℂ (AdelicGroupPoints F G) E}
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "I∞" => 𝓘(ℝ, smoothModel F d)
local notation "IC" => 𝓘(ℝ, ℂ)

/-- A smooth one-parameter subgroup with prescribed initial tangent. -/
def DirectionalFlow (hs : SmoothOfRelativeDimension d G.X.hom) (Y : smoothModel F d)
    (c : ℝ → M) : Prop :=
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  ContMDiff 𝓘(ℝ) I∞ ∞ c ∧ c 0 = 1 ∧ (∀ s t, c (s+t) = c s * c t) ∧
    (mfderiv 𝓘(ℝ) I∞ c 0 (1 : ℝ) : smoothModel F d) = Y

theorem exists_directionalFlow (hs : SmoothOfRelativeDimension d G.X.hom) (Y : smoothModel F d) :
    ∃ c : ℝ → M, DirectionalFlow hs Y c := by
  classical
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  obtain ⟨N, π, hπ, -⟩ := InfinitePlaceGroupPoints.exists_closedMatrixRealization_of_finiteType G
    inferInstance inferInstance
  exact Langlands.LinearLieGroup.exists_smoothOneParameter (A := ArchimedeanMatrix F N)
    (isClosedLinearRealization_matrixRealization_of_smooth F G hs π hπ) Y

theorem DirectionalFlow.project (hG : IsConnectedReductive G) {Y : smoothModel F d} {c : ℝ → M}
    (h : DirectionalFlow hs Y c) :
    DirectionalFlow hs (normOneTangent hs hG Y) (normOneInf hG ∘ c) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  have hp := (normOneInf_smooth hs hG).1
  exact ⟨hp.comp h.1, by rw [Function.comp_apply, h.2.1, map_one],
    fun t u => by simp only [Function.comp_apply, h.2.2.1, map_mul],
    tangent_comp (normOneInf hG) hp h.1 h.2.1 h.2.2.2⟩

variable {y : E} {s : ℂ} (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)

include hρ in
/-- The nonnegative energies in the individual directions sum to the real part
of the scalar minus one. -/
theorem SmoothEigenrow.energy_le (h : SmoothEigenrow hs X ρ y s) (hy : ‖y‖ = 1) (i : Fin n) :
    -(orbitD hs (X i) (orbitD hs (X i) (twistedOrbit ρ 1 y y)) 1).re ≤ s.re - 1 := by
  let f := twistedOrbit ρ 1 y y
  have he : f 1 = 1 := (twistedOrbit_one ρ 1 y y).trans (inner_self_eq_one_of_norm_eq_one hy)
  have hmax (a : M) : (f a).re ≤ (f 1).re := by
    rw [he, Complex.one_re]
    refine (Complex.re_le_norm _).trans ?_
    simp only [f, twistedOrbit, MonoidHom.one_apply, Circle.coe_one, one_mul]
    exact (norm_inner_le_norm _ _).trans (by rw [hρ, hy, one_mul])
  have hval : f 1 - ∑ j, orbitD hs (X j) (orbitD hs (X j) f) 1 = s := by
    simpa only [ellipticValue, f, inner_self_eq_one_of_norm_eq_one hy, mul_one] using h.2 y
  have ht := congrArg Complex.re hval
  rw [Complex.sub_re, he, Complex.one_re, Complex.re_sum] at ht
  have hle := Finset.single_le_sum (f := fun j => -(orbitD hs (X j) (orbitD hs (X j) f) 1).re)
    (fun j _ => neg_nonneg.mpr (orbitD_twice_nonpos hs (X j) f (h.1 y) hmax)) (Finset.mem_univ i)
  rw [Finset.sum_neg_distrib] at hle
  exact hle.trans (by linarith)

include hρ in
/-- An absolute eigenvalue cutoff controls displacement in every frame direction.
Only smoothness of scalar coefficients is needed. -/
theorem SmoothEigenrow.displacement (h : SmoothEigenrow hs X ρ y s) (hy : ‖y‖ = 1)
    {R : ℝ} (hsR : ‖s‖ ≤ R) {i : Fin n} {c : ℝ → M} (hc : DirectionalFlow hs (X i) c)
    (t : ℝ) : ‖ρ (ofInfinite F G (c t)) y - y‖ ≤ Real.sqrt R * |t| := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  let f := twistedOrbit ρ 1 y y
  let r := fun t => (f (c t)).re
  have he : r 0 = 1 := by
    have h1 : f 1 = 1 := (twistedOrbit_one ρ 1 y y).trans (inner_self_eq_one_of_norm_eq_one hy)
    simp only [r, hc.2.1, h1, Complex.one_re]
  have heq (u : ℝ) : ‖ρ (ofInfinite F G (c u)) y - y‖ ^ 2 = 1 - 2 * r u + 1 := by
    rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), hρ, hy, one_pow]
    simp only [r, f, twistedOrbit, MonoidHom.one_apply, Circle.coe_one, one_mul]
    rfl
  have hm (u : ℝ) : r u ≤ r 0 := by
    rw [he]
    linarith [heq u, sq_nonneg ‖ρ (ofInfinite F G (c u)) y - y‖]
  have heX : (mfderiv 𝓘(ℝ) I∞ c 0 (1 : ℝ) : GroupLieAlgebra I∞ M) = X i := hc.2.2.2
  have step (g : M → ℂ) (hg : ContMDiff I∞ IC ∞ g) (u : ℝ) :
      HasDerivAt (fun a => (g (c a)).re) (orbitD hs (X i) g (c u)).re u := by
    have hd := hasDerivAt_mul_smoothOneParameter c hc.1 hc.2.1 hc.2.2.1 g hg 1 u
    simp only [one_mul, heX] at hd
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hd
  have hf : ContMDiff I∞ IC ∞ f := h.1 y
  have hd : ContMDiff I∞ IC ∞ (orbitD hs (X i) f) := contMDiff_groupDirectionalValue I∞ _ hf
  have h2 : HasDerivAt (deriv r) (orbitD hs (X i) (orbitD hs (X i) f) 1).re 0 := by
    have hd' := step _ hd 0
    rw [hc.2.1] at hd'
    rw [show deriv r = _ from funext fun u => (step f hf u).deriv]
    exact hd'
  have hl : 0 < deriv (deriv r) 0 + R := by
    rw [h2.deriv]
    have hle := h.energy_le hρ hy i
    dsimp only [f]
    linarith [Complex.re_le_norm s]
  have hloc := local_quadratic (fun u => (step f hf u).differentiableAt) h2.differentiableAt hm hl
  refine subdivide hρ y (fun u => ofInfinite F G (c u)) (by rw [hc.2.1, map_one])
    (fun u v => by rw [hc.2.2.1, map_mul]) (Real.sqrt R) ?_ t
  filter_upwards [hloc] with u hu
  apply le_of_sq_le_sq _ (by positivity)
  rw [heq, mul_pow, Real.sq_sqrt ((norm_nonneg s).trans hsR), sq_abs]
  linarith

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
