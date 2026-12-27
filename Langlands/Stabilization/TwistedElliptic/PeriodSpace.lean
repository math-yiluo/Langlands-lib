import Langlands.Endoscopy.LocalDuality.ExponentialCup
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Dual.Defs

/-! # Partial periods of a complex dual torus -/

noncomputable section

namespace Langlands.Stabilization.TwistedElliptic.PeriodSpace

open Endoscopy.LocalDuality

set_option autoImplicit false

private theorem period_ne_zero : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

/-- The exponential in coordinates with period one. -/
def expUnit : ℂ →ₗ[ℤ] Additive ℂˣ :=
  AddMonoidHom.toIntLinearMap {
    toFun z := Additive.ofMul (Units.mk0 (periodExp z) (Complex.exp_ne_zero _))
    map_zero' := by
      apply Additive.toMul.injective
      apply Units.ext
      change periodExp 0 = 1
      simp [periodExp]
    map_add' := by
      intro z w
      apply Additive.toMul.injective
      apply Units.ext
      change periodExp (z + w) = periodExp z * periodExp w
      rw [periodExp, mul_add, Complex.exp_add]
      rfl }

theorem expUnit_surjective : Function.Surjective expUnit := by
  intro z
  refine ⟨Complex.log (z.toMul : ℂ) / (2 * Real.pi * Complex.I), ?_⟩
  apply Additive.toMul.injective
  apply Units.ext
  change periodExp _ = (z.toMul : ℂ)
  rw [periodExp, mul_div_cancel₀ _ period_ne_zero, Complex.exp_log (Units.ne_zero _)]

theorem expUnit_eq_zero (z : ℂ) : expUnit z = 0 ↔ ∃ n : ℤ, (n : ℂ) = z := by
  rw [← Additive.toMul.injective.eq_iff, ← Units.val_inj]
  change periodExp z = 1 ↔ _
  rw [periodExp, Complex.exp_eq_one_iff]
  apply exists_congr
  intro n
  rw [mul_comm (n : ℂ), mul_right_inj' period_ne_zero, eq_comm]

variable (M : Type*) [AddCommGroup M]

abbrev Log := M →ₗ[ℤ] ℂ

abbrev Points := M →ₗ[ℤ] Additive ℂˣ

/-- Integral logarithms in the full Lie algebra. -/
def integral : Module.Dual ℤ M →ₗ[ℤ] Log M :=
  LinearMap.llcomp ℤ M ℤ ℂ (Int.castAddHom ℂ).toIntLinearMap

theorem integral_apply (χ : Module.Dual ℤ M) (x : M) : integral M χ x = χ x := rfl

theorem integral_injective : Function.Injective (integral M) := by
  intro χ ψ h
  exact LinearMap.ext fun x => Int.cast_injective (α := ℂ) (LinearMap.congr_fun h x)

/-- Exponential from the full Lie algebra to the complex dual torus. -/
def exponential : Log M →ₗ[ℤ] Points M := LinearMap.llcomp ℤ M ℂ _ expUnit

theorem exponential_apply (f : Log M) (x : M) : exponential M f x = expUnit (f x) := rfl

theorem exponential_surjective [Module.Free ℤ M] : Function.Surjective (exponential M) := by
  intro χ
  obtain ⟨l, hl⟩ := Module.projective_lifting_property expUnit χ expUnit_surjective
  exact ⟨l, hl⟩

theorem exponential_eq_zero (l : Log M) :
    exponential M l = 0 ↔ ∃ χ, integral M χ = l := by
  constructor
  · intro h
    have hz (x : M) := (expUnit_eq_zero (l x)).mp (LinearMap.congr_fun h x)
    choose χ hχ using hz
    let c : M →+ ℤ := {
      toFun := χ
      map_zero' := Int.cast_injective (α := ℂ) (by rw [Int.cast_zero, hχ, map_zero])
      map_add' := fun x y => Int.cast_injective (α := ℂ)
        (by rw [Int.cast_add, hχ, hχ, hχ, map_add]) }
    exact ⟨c.toIntLinearMap, LinearMap.ext hχ⟩
  · rintro ⟨χ, rfl⟩
    exact LinearMap.ext fun x => (expUnit_eq_zero _).mpr ⟨χ x, rfl⟩

variable {M} {N : Type*} [AddCommGroup N] (v : M →ₗ[ℤ] N)

/-- Divide by the integral logarithms pulled back along `v`. -/
abbrev Space := Log M ⧸ LinearMap.range ((integral M).comp (LinearMap.lcomp ℤ ℤ v))

/-- The logarithm class modulo the partial periods. -/
def project : Log M →ₗ[ℤ] Space v :=
  (LinearMap.range ((integral M).comp (LinearMap.lcomp ℤ ℤ v))).mkQ

theorem project_surjective : Function.Surjective (project v) := Submodule.mkQ_surjective _

theorem project_eq_zero (l : Log M) :
    project v l = 0 ↔ ∃ χ : Module.Dual ℤ N, integral M (χ.comp v) = l :=
  Submodule.Quotient.mk_eq_zero _

/-- Exponentiation still lands in the full dual torus. -/
def exp : Space v →ₗ[ℤ] Points M :=
  (LinearMap.range ((integral M).comp (LinearMap.lcomp ℤ ℤ v))).liftQ (exponential M) (by
    rintro _ ⟨χ, rfl⟩
    exact (exponential_eq_zero M _).mpr ⟨χ.comp v, rfl⟩)

theorem exp_project (l : Log M) : exp v (project v l) = exponential M l := rfl

theorem exp_eq_zero (e : Space v) :
    exp v e = 0 ↔ ∃ χ, project v (integral M χ) = e := by
  obtain ⟨l, rfl⟩ := project_surjective v e
  constructor
  · rw [exp_project, exponential_eq_zero]
    rintro ⟨χ, rfl⟩
    exact ⟨χ, rfl⟩
  · rintro ⟨χ, hχ⟩
    rw [← hχ, exp_project, exponential_eq_zero]
    exact ⟨χ, rfl⟩

variable [Module.Free ℤ N]

/-- The moving torus in the partial period space. -/
def move : Points N →ₗ[ℤ] Space v :=
  (exponential N).liftOfSurjective (exponential_surjective N)
    ⟨(project v).comp (LinearMap.lcomp ℤ ℂ v), by
      intro l hl
      obtain ⟨χ, rfl⟩ := (exponential_eq_zero N l).mp hl
      exact (project_eq_zero v _).mpr ⟨χ, rfl⟩⟩

theorem move_exponential (l : Log N) :
    move v (exponential N l) = project v (l.comp v) :=
  LinearMap.equivOfSurjective_apply _ _

theorem exp_move (z : Points N) : exp v (move v z) = z.comp v := by
  obtain ⟨l, rfl⟩ := exponential_surjective N z
  rw [move_exponential]
  rfl

theorem move_injective (hv : Function.Injective (LinearMap.lcomp ℤ ℂ v)) :
    Function.Injective (move v) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨l, rfl⟩ := exponential_surjective N z
  rw [move_exponential, project_eq_zero] at hz
  obtain ⟨χ, hχ⟩ := hz
  exact (exponential_eq_zero N _).mpr ⟨χ, hv hχ⟩

end Langlands.Stabilization.TwistedElliptic.PeriodSpace
