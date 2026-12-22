import Langlands.TraceFormula.Ordinary.ArchNormOne
import Langlands.TraceFormula.Ordinary.ArchTruncation

/-! # Invariant derivatives in the split central decomposition -/

noncomputable section

open Langlands.RealReductive Function
open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.TraceFormula.Ordinary.Arch.Split

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) (hR : R.IsInnerType)

local notation "S" => R.zeroReductive hR

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

/-- Restriction in exponential charts, without a support or decay hypothesis. -/
def restrictSmooth : smooth R →ₗ[ℂ] smooth (S) where
  toFun f := ⟨fun m => f.val m, R.contMDiff_restrict hR f.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem left_restrict (X : (S).lieAlgebra) (f : smooth R) :
    left (S) X (restrictSmooth R hR f) =
      restrictSmooth R hR (left R (R.zeroLieInclusion hR X) f) := by
  refine Subtype.ext (funext fun m => ?_)
  change deriv (fun t : ℝ => f.val ↑(m * (S).exp (t • X))) 0 =
    deriv (fun t : ℝ => f.val (↑m * R.exp (t • R.zeroLieInclusion hR X))) 0
  simp only [Subgroup.coe_mul, R.coe_exp_zeroReductive, map_smul]

theorem right_restrict (X : (S).lieAlgebra) (f : smooth R) :
    right (S) X (restrictSmooth R hR f) =
      restrictSmooth R hR (right R (R.zeroLieInclusion hR X) f) := by
  refine Subtype.ext (funext fun m => ?_)
  change deriv (fun t : ℝ => f.val ↑((S).exp (t • X) * m)) 0 =
    deriv (fun t : ℝ => f.val (R.exp (t • R.zeroLieInclusion hR X) * ↑m)) 0
  simp only [Subgroup.coe_mul, R.coe_exp_zeroReductive, map_smul]

theorem mixed_restrict (l r : List (S).lieAlgebra) (f : smooth R) :
    mixed (S) (l, r) (restrictSmooth R hR f) =
      restrictSmooth R hR (mixed R (l.map (R.zeroLieInclusion hR), r.map (R.zeroLieInclusion hR)) f) := by
  induction l with
  | cons X l ih => exact (congrArg (left (S) X) ih).trans (left_restrict R hR X _)
  | nil =>
    induction r with
    | nil => rfl
    | cons X r ih => exact (congrArg (right (S) X) ih).trans (right_restrict R hR X _)

variable (ζ : R.splitComponent →* Circle) (hζ : Continuous ζ)

/-- Extension by the inverse character on the split central factor. -/
def extendSmooth (hζ : Continuous ζ) : smooth (S) →ₗ[ℂ] smooth R where
  toFun f := ⟨_, R.contMDiff_extendTestFunction hR (splitCharacter R ζ)
    (continuous_splitCharacter R ζ hζ) f.property⟩
  map_add' f g := Subtype.ext (funext fun _ => mul_add _ (f.val _) (g.val _))
  map_smul' c f := Subtype.ext (funext fun _ => mul_left_comm _ c (f.val _))

@[simp] theorem extendSmooth_apply (f : smooth (S)) (g : G) :
    (extendSmooth R hR ζ hζ f).val g =
      (ζ (R.splitProjection hR g) : ℂ)⁻¹ * f.val (R.zeroProjection hR g) := rfl

private def twist (hζ : Continuous ζ) : smooth R :=
  extendSmooth R hR ζ hζ ⟨fun _ => 1, by
    let := (S).expChartedSpace
    rw [mem_smooth]
    exact contMDiff_const⟩

private theorem twist_apply (g : G) : (twist R hR ζ hζ).val g =
    (splitCharacter R ζ (R.splitProjection hR g) : ℂ) := mul_one _

private def pull (f : smooth (S)) : smooth R :=
  extendSmooth R hR 1 continuous_const f

private theorem pull_apply (f : smooth (S)) (g : G) :
    (pull R hR f).val g = f.val (R.zeroProjection hR g) := by
  change (↑((1 : R.splitComponent →* Circle) (R.splitProjection hR g)) : ℂ)⁻¹ *
    f.val (R.zeroProjection hR g) = _
  simp

private theorem extend_eq (f : smooth (S)) : extendSmooth R hR ζ hζ f =
    pointwise R (twist R hR ζ hζ) (pull R hR f) := by
  refine Subtype.ext (funext fun g => ?_)
  change _ = (twist R hR ζ hζ).val g * (pull R hR f).val g
  rw [twist_apply, pull_apply]; rfl

/-- Infinitesimal inverse character along a direction in the ambient group. -/
def rate (X : R.lieAlgebra) : ℂ :=
  deriv (fun t : ℝ => (splitCharacter R ζ (R.splitProjection hR (R.exp (t • X))) : ℂ)) 0

private theorem left_twist (X : R.lieAlgebra) : left R X (twist R hR ζ hζ) =
    rate R hR ζ X • twist R hR ζ hζ := by
  refine Subtype.ext (funext fun g => ?_)
  change deriv (fun t : ℝ => (twist R hR ζ hζ).val (g * R.exp (t • X))) 0 =
    rate R hR ζ X * (twist R hR ζ hζ).val g
  simp only [twist_apply, map_mul, Units.val_mul, deriv_const_mul_field, rate]
  exact mul_comm _ _

private theorem right_twist (X : R.lieAlgebra) : right R X (twist R hR ζ hζ) =
    rate R hR ζ X • twist R hR ζ hζ := by
  refine Subtype.ext (funext fun g => ?_)
  change deriv (fun t : ℝ => (twist R hR ζ hζ).val (R.exp (t • X) * g)) 0 =
    rate R hR ζ X * (twist R hR ζ hζ).val g
  simp only [twist_apply, map_mul, Units.val_mul, deriv_mul_const_field, rate]

theorem left_extend {D : R.lieAlgebra →ₗ[ℝ] (R.zeroReductive hR).lieAlgebra}
    (hD : ∀ X, R.zeroProjection hR (R.exp X) = (S).exp (D X))
    (X : R.lieAlgebra) (f : smooth (S)) :
    left R X (extendSmooth R hR ζ hζ f) = rate R hR ζ X • extendSmooth R hR ζ hζ f +
      extendSmooth R hR ζ hζ (left (S) (D X) f) := by
  have he : left R X (pull R hR f) = pull R hR (left (S) (D X) f) := by
    refine Subtype.ext (funext fun g => ?_)
    rw [pull_apply]
    change deriv (fun t : ℝ => (pull R hR f).val (g * R.exp (t • X))) 0 =
      deriv (fun t : ℝ => f.val (R.zeroProjection hR g * (S).exp (t • D X))) 0
    simp only [pull_apply, map_mul, hD, map_smul]
  rw [extend_eq, left_pointwise, left_twist, he, extend_eq]
  exact congrArg (· + _) (Subtype.ext (funext fun _ => mul_assoc _ _ _))

theorem right_extend {D : R.lieAlgebra →ₗ[ℝ] (R.zeroReductive hR).lieAlgebra}
    (hD : ∀ X, R.zeroProjection hR (R.exp X) = (S).exp (D X))
    (X : R.lieAlgebra) (f : smooth (S)) :
    right R X (extendSmooth R hR ζ hζ f) = rate R hR ζ X • extendSmooth R hR ζ hζ f +
      extendSmooth R hR ζ hζ (right (S) (D X) f) := by
  have he : right R X (pull R hR f) = pull R hR (right (S) (D X) f) := by
    refine Subtype.ext (funext fun g => ?_)
    rw [pull_apply]
    change deriv (fun t : ℝ => (pull R hR f).val (R.exp (t • X) * g)) 0 =
      deriv (fun t : ℝ => f.val ((S).exp (t • D X) * R.zeroProjection hR g)) 0
    simp only [pull_apply, map_mul, hD, map_smul]
  rw [extend_eq, right_pointwise, right_twist, he, extend_eq]
  exact congrArg (· + _) (Subtype.ext (funext fun _ => mul_assoc _ _ _))

end Langlands.TraceFormula.Ordinary.Arch.Split
