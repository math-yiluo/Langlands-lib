import Langlands.TraceFormula.TwistedDiscrete.SmoothEigenblock

/-! # Polynomial exponential modes of a symmetric radial equation -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

open CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj InnerProductSpace Manifold ContDiff Matrix.Norms.Operator
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints Langlands.Geometry.Manifold

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

universe v
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  (hs : SmoothOfRelativeDimension d G.X.hom) (X : Fin n → smoothModel F d)
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ρ : Representation ℂ (AdelicGroupPoints F G) E} (hρ : ∀ g y, ‖ρ g y‖ = ‖y‖)
local notation "H" => AdelicGroupPoints F G
local notation "H∞" => InfiniteAdelicGroupPoints F G
local notation "I∞" => 𝓘(ℝ, smoothModel F d)
local notation "IC" => 𝓘(ℝ, ℂ)

/-- A smooth row and the vector representing its elliptic image at frequency zero. -/
def HasEllipticImage (ρ : Representation ℂ H E) (x z : E) : Prop :=
  (let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
   let := smoothChartedSpace F G hs
   ∀ y, ContMDiff I∞ IC ∞ (twistedOrbit ρ 1 x y)) ∧
  ∀ y, ellipticValue hs X (twistedOrbit ρ 1 x y) = ⟪z, y⟫_ℂ

/-- Coefficients of `exp (-r*t) * ∑ b j * t^j / j!` for the equation
`A f = s f + f''`, where `A` is the elliptic operator on the boundary. -/
def HasRadialEigenchain (ρ : Representation ℂ H E) (s : ℝ) (r : ℂ) (b : ℕ → E) : Prop :=
  0 < r.re ∧ (∃ N, ∀ j, N ≤ j → b j = 0) ∧
    ∀ j, HasEllipticImage hs X ρ (b j)
      (((s : ℂ) + r ^ 2) • b j - (2 * r) • b (j + 1) + b (j + 2))

variable {hs X} {x y z w : E} {s : ℝ} {r : ℂ} {b : ℕ → E}

include hρ in
/-- Symmetry on smooth rows, allowing a general image vector on each side. -/
theorem HasEllipticImage.pairing (hx : HasEllipticImage hs X ρ x z)
    (hy : HasEllipticImage hs X ρ y w) : ⟪z, y⟫_ℂ = ⟪x, w⟫_ℂ := by
  have h (a : H∞) : twistedOrbit ρ 1 x y a = star (twistedOrbit ρ 1 y x a⁻¹) := by
    simp only [twistedOrbit, MonoidHom.one_apply, Circle.coe_one, one_mul]
    rw [Complex.star_def, inner_conj_symm, map_inv, ← inner_map_map_of_norm hρ (ofInfinite F G a)
      (ρ _ x), ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have he : ellipticValue hs X (twistedOrbit ρ 1 x y) =
      star (ellipticValue hs X (twistedOrbit ρ 1 y x)) := by
    rw [ellipticValue, ellipticValue, star_sub, star_sum, h, inv_one]
    exact congrArg (_ - ·) (Finset.sum_congr rfl fun i _ =>
      orbitD_twice_star hs (X i) _ _ h ⟨hx.1 y, hy.1 x⟩)
  rw [hx.2 y, hy.2 x, Complex.star_def, inner_conj_symm] at he
  exact he

omit [LocallyOfFiniteType G.X.hom] in
theorem HasEllipticImage.eigenrow {a : ℂ} (h : HasEllipticImage hs X ρ x (a • x)) :
    SmoothEigenrow hs X ρ x (star a) := by
  refine ⟨h.1, fun y => ?_⟩
  rw [h.2 y, inner_smul_left, Complex.star_def]

include hρ in
/-- An eigenvector cannot be the nonzero error term in a generalized
row at the same spectral value. -/
theorem HasEllipticImage.no_chain {a c : ℂ} (hc : c ≠ 0)
    (hx : HasEllipticImage hs X ρ x (a • x - c • y))
    (hy : HasEllipticImage hs X ρ y (a • y)) : y = 0 := by
  by_contra hne
  have ha : star a = a := by
    have h := hy.eigenrow.real hρ hne
    rwa [star_star, eq_comm] at h
  have h := hx.pairing hρ hy
  rw [inner_sub_left, inner_smul_left, inner_smul_left, inner_smul_right,
    ← Complex.star_def, ha, sub_eq_self] at h
  exact mul_ne_zero (star_ne_zero.mpr hc) (inner_self_ne_zero.mpr hne) h

namespace HasRadialEigenchain

variable (h : HasRadialEigenchain hs X ρ s r b)
include h hρ

/-- No positive-degree coefficient can survive. -/
theorem vanish (j : ℕ) : b (j + 1) = 0 := by
  obtain ⟨N, hN⟩ := h.2.1
  have hr : r ≠ 0 := fun hr => h.1.ne' (by rw [hr, Complex.zero_re])
  have step (k : ℕ) (hk : ∀ l, k + 2 ≤ l → b l = 0) : b (k + 1) = 0 := by
    have h₁ := h.2.2 k
    have h₂ := h.2.2 (k + 1)
    rw [hk (k + 2) le_rfl, add_zero] at h₁
    rw [hk (k + 1 + 1) le_rfl, hk (k + 1 + 2) (by omega), smul_zero, sub_zero, add_zero] at h₂
    exact h₁.no_chain hρ (mul_ne_zero (by norm_num) hr) h₂
  induction N with
  | zero => exact hN _ (Nat.zero_le _)
  | succ N ih =>
    cases N with
    | zero => exact hN _ (by omega)
    | succ k =>
      refine ih fun l hl => ?_
      by_cases he : l = k + 1
      · exact he.symm ▸ step k hN
      · exact hN _ (by omega)

theorem constant_image : HasEllipticImage hs X ρ (b 0) (((s : ℂ) + r ^ 2) • b 0) := by
  have he := h.2.2 0
  rw [h.vanish hρ 0, h.vanish hρ 1, smul_zero, sub_zero, add_zero] at he
  exact he

/-- The decaying rate of a nonzero mode is real. -/
theorem real_rate (hb : b 0 ≠ 0) : (r.re : ℂ) = r := by
  have hr := (h.constant_image hρ).eigenrow.real hρ hb
  rw [star_star, Complex.star_def] at hr
  have him := congrArg Complex.im hr
  simp only [Complex.conj_im, Complex.add_im, Complex.ofReal_im, zero_add,
    pow_two, Complex.mul_im] at him
  have hz : r.re * r.im = 0 := by linarith
  exact Complex.ext rfl (by rw [Complex.ofReal_im, (mul_eq_zero.mp hz).resolve_left h.1.ne'])

/-- In particular the threshold in the weak eigenrow convention is real. -/
theorem eigenrow : SmoothEigenrow hs X ρ (b 0) ((s + r.re ^ 2 : ℝ) : ℂ) := by
  have he := h.constant_image hρ
  have heq : ((s : ℂ) + r ^ 2) • b 0 = ((s + r.re ^ 2 : ℝ) : ℂ) • b 0 := by
    by_cases hb : b 0 = 0
    · simp [hb]
    rw [Complex.ofReal_add, Complex.ofReal_pow, h.real_rate hρ hb]
  rw [heq] at he
  simpa only [Complex.star_def, Complex.conj_ofReal] using he.eigenrow

/-- Reduction of the full polynomial exponential to a single real exponential,
including the case of the zero mode. -/
theorem sum_eq (N : ℕ) (t : ℝ) :
    Complex.exp (-r * t) • (∑ j ∈ Finset.range (N + 1), ((t : ℂ) ^ j / j.factorial) • b j) =
      (Real.exp (-r.re * t) : ℂ) • b 0 := by
  rw [Finset.sum_eq_single 0]
  · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul]
    by_cases hb : b 0 = 0
    · simp [hb]
    rw [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
      h.real_rate hρ hb]
  · intro j _ hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [h.vanish hρ k, smul_zero]
  · simp

end HasRadialEigenchain
end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
