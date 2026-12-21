import Langlands.TraceFormula.TwistedDiscrete.NormOneEigenrow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Star

/-! # Hermitian symmetry and smooth elliptic eigenspaces -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

open CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj InnerProductSpace Manifold ContDiff Matrix.Norms.Operator
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints Langlands.Geometry.Manifold

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

universe v

private theorem second_reflect (f : ℝ → ℂ) :
    deriv (deriv (fun t => star (f (-t)))) 0 = star (deriv (deriv f) 0) := by
  have he : deriv (fun t => f (-t)) = -(fun t => deriv f (-t)) :=
    funext (deriv_comp_neg f)
  rw [deriv.star', he, deriv.star, deriv.neg, deriv_comp_neg, neg_zero, neg_neg]

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  (hs : SmoothOfRelativeDimension d G.X.hom) (X : Fin n → smoothModel F d)
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ρ : Representation ℂ (AdelicGroupPoints F G) E} (hρ : ∀ g y, ‖ρ g y‖ = ‖y‖)
local notation "H" => AdelicGroupPoints F G
local notation "H∞" => InfiniteAdelicGroupPoints F G
local notation "I∞" => 𝓘(ℝ, smoothModel F d)
local notation "IC" => 𝓘(ℝ, ℂ)

/-- The invariant second derivative at the identity commutes with the involution
`f(a) ↦ conj (f(a⁻¹))` on smooth coefficients. -/
theorem orbitD_twice_star (Y : smoothModel F d) (f g : H∞ → ℂ)
    (h : ∀ a, f a = star (g a⁻¹))
    (hfg : let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
           let := smoothChartedSpace F G hs
           ContMDiff I∞ IC ∞ f ∧ ContMDiff I∞ IC ∞ g) :
    orbitD hs Y (orbitD hs Y f) 1 = star (orbitD hs Y (orbitD hs Y g) 1) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  obtain ⟨N, π, hπ, -⟩ := InfinitePlaceGroupPoints.exists_closedMatrixRealization_of_finiteType G
    inferInstance inferInstance
  obtain ⟨c, hc, hc0, hadd, hcY⟩ := Langlands.LinearLieGroup.exists_smoothOneParameter
    (A := ArchimedeanMatrix F N)
    (isClosedLinearRealization_matrixRealization_of_smooth F G hs π hπ) Y
  have heY : (mfderiv 𝓘(ℝ, ℝ) I∞ c 0 (1 : ℝ) : GroupLieAlgebra I∞ H∞) = Y := hcY
  have diff (u : H∞ → ℂ) (hu : ContMDiff I∞ IC ∞ u) :
      deriv (fun t => u (c t)) = fun t => orbitD hs Y u (c t) := by
    funext t
    have hd := hasDerivAt_mul_smoothOneParameter c hc hc0 hadd u hu 1 t
    simp only [one_mul, heY] at hd
    exact hd.deriv
  have step (u : H∞ → ℂ) (hu : ContMDiff I∞ IC ∞ u) :
      orbitD hs Y (orbitD hs Y u) 1 = deriv (deriv (fun t => u (c t))) 0 := by
    have hd : ContMDiff I∞ IC ∞ (orbitD hs Y u) := contMDiff_groupDirectionalValue I∞ Y hu
    simp only [diff u hu, diff _ hd, hc0]
  have he : (fun t => f (c t)) = fun t => star (g (c (-t))) := by
    funext t
    have hinv : c (-t) = (c t)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← hadd, neg_add_cancel, hc0])
    rw [h, hinv]
  rw [step _ hfg.1, step _ hfg.2, he]
  exact second_reflect (fun t => g (c t))

variable {hs X} {x y : E} {s t : ℂ}

include hρ in
/-- Hermitian symmetry for two weak smooth eigenrows. -/
theorem SmoothEigenrow.pairing (hx : SmoothEigenrow hs X ρ x s)
    (hy : SmoothEigenrow hs X ρ y t) : s * inner ℂ x y = star t * inner ℂ x y := by
  have h (a : H∞) : twistedOrbit ρ 1 x y a = star (twistedOrbit ρ 1 y x a⁻¹) := by
    simp only [twistedOrbit, MonoidHom.one_apply, Circle.coe_one, one_mul]
    rw [Complex.star_def, inner_conj_symm, map_inv, ← inner_map_map_of_norm hρ (ofInfinite F G a)
      (ρ _ x), ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have he : ellipticValue hs X (twistedOrbit ρ 1 x y) =
      star (ellipticValue hs X (twistedOrbit ρ 1 y x)) := by
    rw [ellipticValue, ellipticValue, star_sub, star_sum, h, inv_one]
    exact congrArg (_ - ·) (Finset.sum_congr rfl fun i _ =>
      orbitD_twice_star hs (X i) _ _ h ⟨hx.1 y, hy.1 x⟩)
  rw [hx.2 y, hy.2 x, star_mul', Complex.star_def, inner_conj_symm] at he
  exact he

include hρ in
theorem SmoothEigenrow.real (hx : SmoothEigenrow hs X ρ x s) (hne : x ≠ 0) : star s = s :=
  (mul_right_cancel₀ (inner_self_ne_zero.mpr hne) (hx.pairing hρ hx)).symm

include hρ in
theorem SmoothEigenrow.orthogonal (hx : SmoothEigenrow hs X ρ x s)
    (hy : SmoothEigenrow hs X ρ y t) (hne : s ≠ t) : inner ℂ x y = 0 := by
  by_cases h : y = 0
  · simp [h]
  have he := hx.pairing hρ hy
  rw [hy.real hρ h] at he
  exact by_contra fun hn => hne (mul_right_cancel₀ hn he)

omit [LocallyOfFiniteType G.X.hom] in
private theorem ellipticValue_add {f g : H∞ → ℂ}
    (hfg : let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
           let := smoothChartedSpace F G hs
           ContMDiff I∞ IC ∞ f ∧ ContMDiff I∞ IC ∞ g) :
    ellipticValue hs X (f + g) = ellipticValue hs X f + ellipticValue hs X g := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  have step (i : Fin n) (a b : H∞ → ℂ) (ha : ContMDiff I∞ IC ∞ a) (hb : ContMDiff I∞ IC ∞ b) :
      orbitD hs (X i) (a + b) = orbitD hs (X i) a + orbitD hs (X i) b :=
    funext fun z => groupDirectionalValue_add I∞ (X i) ha hb z
  rw [ellipticValue, ellipticValue, ellipticValue, Pi.add_apply, sub_add_sub_comm,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [step i f g hfg.1 hfg.2, step i (orbitD hs (X i) f) (orbitD hs (X i) g)
    (contMDiff_groupDirectionalValue I∞ (X i) hfg.1)
    (contMDiff_groupDirectionalValue I∞ (X i) hfg.2), Pi.add_apply]

omit [LocallyOfFiniteType G.X.hom] in
private theorem ellipticValue_smul (a : ℂ) {f : H∞ → ℂ}
    (hf : let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
          let := smoothChartedSpace F G hs
          ContMDiff I∞ IC ∞ f) : ellipticValue hs X (a • f) = a * ellipticValue hs X f := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  have step (i : Fin n) (g : H∞ → ℂ) (hg : ContMDiff I∞ IC ∞ g) :
      orbitD hs (X i) (a • g) = a • orbitD hs (X i) g :=
    funext fun z => groupDirectionalValue_const_smul I∞ (X i) a hg z
  rw [ellipticValue, ellipticValue, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [step i f hf, step i (orbitD hs (X i) f) (contMDiff_groupDirectionalValue I∞ (X i) hf),
    Pi.smul_apply, smul_eq_mul]

/-- The weak scalar relation defines a complex subspace, although its row
variable enters the coefficient conjugate-linearly. -/
def smoothEigenblock (hs : SmoothOfRelativeDimension d G.X.hom) (X : Fin n → smoothModel F d)
    (ρ : Representation ℂ H E) (s : ℂ) : Submodule ℂ E where
  carrier := {x | SmoothEigenrow hs X ρ x s}
  zero_mem' := by
    let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    let := smoothChartedSpace F G hs
    have he (v : E) : twistedOrbit ρ 1 0 v = 0 := by ext; simp [twistedOrbit]
    constructor
    · intro _ _ v
      rw [he]
      exact contMDiff_const
    · intro v
      have hzero : ellipticValue hs X 0 = 0 := by
        have h := ellipticValue_smul (hs := hs) (X := X) (f := 0) 0 contMDiff_const
        simpa using h
      rw [he, hzero, inner_zero_left, mul_zero]
  add_mem' := by
    intro x y hx hy
    change SmoothEigenrow hs X ρ x s at hx
    change SmoothEigenrow hs X ρ y s at hy
    have he (v : E) : twistedOrbit ρ 1 (x + y) v =
        twistedOrbit ρ 1 x v + twistedOrbit ρ 1 y v := by
      funext z
      simp [twistedOrbit]
    constructor
    · intro _ _ v
      rw [he]
      exact (hx.1 v).add (hy.1 v)
    · intro v
      rw [he, ellipticValue_add ⟨hx.1 v, hy.1 v⟩, hx.2, hy.2, inner_add_left, mul_add]
  smul_mem' := by
    intro a x hx
    change SmoothEigenrow hs X ρ x s at hx
    have he (v : E) : twistedOrbit ρ 1 (a • x) v = star a • twistedOrbit ρ 1 x v := by
      funext z
      simp [twistedOrbit, mul_comm]
    constructor
    · intro _ _ v
      rw [he]
      exact (((ContinuousLinearMap.mul ℝ ℂ) (star a)).contDiff (n := ∞)).contMDiff.comp (hx.1 v)
    · intro v
      rw [he, ellipticValue_smul _ (hx.1 v), hx.2, inner_smul_left, Complex.star_def, mul_left_comm]

include hρ in
theorem smoothEigenblock_orthogonal : Pairwise fun s t =>
    smoothEigenblock hs X ρ s ⟂ smoothEigenblock hs X ρ t :=
  fun s t hne => Submodule.isOrtho_iff_inner_eq.mpr fun _ hx _ hy =>
    SmoothEigenrow.orthogonal (hs := hs) (X := X) (s := s) (t := t) hρ hx hy hne

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
