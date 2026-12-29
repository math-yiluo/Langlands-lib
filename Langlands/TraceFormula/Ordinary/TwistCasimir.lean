import Langlands.TraceFormula.Ordinary.Radius
import Langlands.Stabilization.Spectral.CasimirRadius

/-! # A shifted Casimir on a relative twist axis -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

open Langlands.Analysis Langlands.RealReductive Langlands.Algebra.HarishChandra
open Langlands.Stabilization.Spectral

namespace Langlands.TraceFormula.Ordinary

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  (C : CartanFrame L) (B : CartanCasimir C.H)
  (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An affine family of Harish-Chandra parameters with negative definite
real quadratic part in the twist variables. -/
structure CasimirAxis where
  base : C.H →ₗ[ℂ] ℂ
  shift : E →ₗ[ℝ] (C.H →ₗ[ℂ] ℂ)
  negative : ∀ x ≠ 0, (B.quadratic (shift x)).re < 0

namespace CasimirAxis

variable {C B E} (A : CasimirAxis C B E)

private theorem quadratic_pos (hp : B.Nonnegative C.basis) (f : C.H →ₗ[ℂ] ℂ)
    (hf : ∀ i, (f (C.basis i)).im = 0) (hn : f ≠ 0) : 0 < (B.quadratic f).re := by
  let b := C.basis
  let D := B.form.restrict C.H.toSubmodule
  let T := (D.toDual B.cartan).symm
  have hpair (a : C.H →ₗ[ℂ] ℂ) (x : C.H) : D (T a) x = a x :=
    LinearMap.BilinForm.apply_toDual_symm_apply (B := D) (hB := B.cartan) a x
  by_contra! h
  have hz : f (T f) = 0 :=
    Complex.ext (le_antisymm h (hp f hf).1) (hp f hf).2
  apply hn
  apply T.injective
  rw [map_zero]
  apply b.repr.injective
  ext i : 1
  let g := b.coord i
  have hg (j) : (g (C.basis j)).im = 0 := by
    classical
    simp [g, b, Module.Basis.coord_apply, Finsupp.single_apply]
    split <;> simp
  have hs : f (T g) = g (T f) :=
    (hpair f _).symm.trans ((B.symmetric.eq _ _).trans (hpair g _))
  have hq (r : ℝ) : 0 ≤ (g (T g)).re + 2 * r * (g (T f)).re ∧
      (g (T g)).im + 2 * r * (g (T f)).im = 0 := by
    have h' := hp (g + (r : ℂ) • f) (fun j => by
      simp [LinearMap.add_apply, hg, hf])
    change 0 ≤ ((g + (r : ℂ) • f) (T (g + (r : ℂ) • f))).re ∧
      ((g + (r : ℂ) • f) (T (g + (r : ℂ) • f))).im = 0 at h'
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hs, hz, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_re, Complex.zero_im] at h'
    constructor <;> linarith
  rw [map_zero]
  change g (T f) = 0
  apply Complex.ext
  · change (g (T f)).re = 0
    by_contra hne
    have he := (hq ((-(g (T g)).re - 1) / (g (T f)).re)).1
    rw [mul_assoc, div_mul_cancel₀ _ hne] at he
    linarith [(hq 0).1]
  · change (g (T f)).im = 0
    linarith [(hq 0).2, (hq 1).2]

/-- A faithful imaginary shift suffices for a nonnegative real Cartan form.
Nondegeneracy turns semidefiniteness into strict definiteness. -/
def of_imaginary (hp : B.Nonnegative C.basis) (f : C.H →ₗ[ℂ] ℂ)
    (u : E →ₗ[ℝ] (C.H →ₗ[ℂ] ℂ)) (hu : Function.Injective u)
    (hi : ∀ x i, (u x (C.basis i)).re = 0) : CasimirAxis C B E where
  base := f
  shift := u
  negative x hx := by
    have hx' : u x ≠ 0 := by simpa using hu.ne hx
    have h := quadratic_pos hp ((-Complex.I) • u x)
      (fun i => by simp [hi]) (smul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hx')
    have he : B.quadratic ((-Complex.I) • u x) = - B.quadratic (u x) := by
      simp only [CartanCasimir.quadratic, bilinFormInverseCovectorQuadratic, map_smul,
        LinearMap.smul_apply, smul_eq_mul]
      rw [← mul_assoc, neg_mul_neg, Complex.I_mul_I, neg_one_mul]
    simpa only [he, Complex.neg_re, neg_pos] using h

private def linearTerm (x : E) : ℝ :=
  (B.quadratic (A.base + A.shift x)).re - (B.quadratic A.base).re - (B.quadratic (A.shift x)).re

private theorem along_ray (r : ℝ) (x : E) :
    (B.quadratic (A.base + A.shift (r • x))).re = (B.quadratic A.base).re +
      r * A.linearTerm x + r ^ 2 * (B.quadratic (A.shift x)).re := by
  have he : A.shift (r • x) = (r : ℂ) • A.shift x := by
    rw [map_smul]
    ext y : 1
    exact Complex.real_smul
  rw [he]
  simp only [linearTerm, CartanCasimir.quadratic, bilinFormInverseCovectorQuadratic,
    map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

variable [FiniteDimensional ℝ E]

private theorem continuous_quadratic (f : C.H →ₗ[ℂ] ℂ) :
    Continuous fun x => (B.quadratic (f + A.shift x)).re := by
  have hc (y : C.H) : Continuous fun x => (f + A.shift x) y := by
    let v : E →ₗ[ℝ] ℂ :=
      { toFun := fun x => A.shift x y
        map_add' := fun _ _ => by rw [map_add]; rfl
        map_smul' := fun _ _ => by rw [map_smul]; rfl }
    exact continuous_const.add v.continuous_of_finiteDimensional
  simp only [CartanCasimir.quadratic, bilinFormInverseCovectorQuadratic_eq_sum _ _ C.basis]
  exact Complex.continuous_re.comp (continuous_finsetSum _ fun i _ => (hc _).mul (hc _))

private theorem bound : ∃ M : ℝ, ∀ x : E,
    ‖x‖ + (B.quadratic (A.base + A.shift x)).re ≤ M := by
  let q (x : E) := (B.quadratic (A.shift x)).re
  let l (x : E) := 1 + A.linearTerm x
  let s := Metric.sphere (0 : E) 1
  have hq (x : E) (hx : x ∈ s) : 0 < -q x := by
    apply neg_pos.mpr
    apply A.negative
    rintro rfl
    simp [s] at hx
  have cq : Continuous q := by simpa only [zero_add] using A.continuous_quadratic 0
  have cl : Continuous l := continuous_const.add
    (((A.continuous_quadratic A.base).sub continuous_const).sub cq)
  have hc : ContinuousOn (fun x => l x ^ 2 / (4 * -q x)) s :=
    (cl.pow 2).continuousOn.div (continuous_const.mul cq.neg).continuousOn
      (fun x hx => (mul_pos (by norm_num) (hq x hx)).ne')
  obtain ⟨M,hM⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn hc
  refine ⟨(B.quadratic A.base).re + |M|, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  let y := ‖x‖⁻¹ • x
  have hn := norm_pos_iff.mpr hx
  have hy : y ∈ s := by
    simp [y, s, norm_smul, hn.ne']
  have hd := mul_pos (show (0 : ℝ) < 4 by norm_num) (hq y hy)
  have hl : ‖x‖ * l y + ‖x‖ ^ 2 * q y ≤ |M| := by
    apply le_trans _ ((le_abs_self _).trans ((hM y hy).trans (le_abs_self M)))
    apply (le_div_iff₀ hd).mpr
    nlinarith only [sq_nonneg (l y + 2 * q y * ‖x‖)]
  have he := A.along_ray ‖x‖ y
  rw [show ‖x‖ • y = x from smul_inv_smul₀ hn.ne' x] at he
  rw [he]
  dsimp only [l, q] at hl
  linarith

/-- One real scalar shift works on the entire axis, allowing a nonzero
linear term and also a zero-dimensional axis. -/
theorem exists_offset : ∃ a : ℝ, ∀ (x : E)
    (χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) →ₐ[ℂ] ℂ),
    IsHarishChandraParameter C.H (A.base + A.shift x) χ →
      1 + ‖x‖ ≤ ‖(a : ℂ) - χ B.element‖ := by
  obtain ⟨W⟩ := C.split.nonempty_weightBasis
  obtain ⟨X,hX⟩ := W.exists_isRealRegular
  obtain ⟨M,hM⟩ := A.bound
  refine ⟨1 + M - (B.quadratic (W.rho X)).re, fun x χ hχ => ?_⟩
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.sub_re, Complex.ofReal_re, B.value C.split W hX hχ, Complex.sub_re]
  linarith [hM x]

end CasimirAxis
end Langlands.TraceFormula.Ordinary
