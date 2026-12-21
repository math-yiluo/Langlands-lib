import Langlands.TraceFormula.Ordinary.ArchQuotient
import Langlands.TraceFormula.Ordinary.CentralTest

/-! # Central character and mixed invariant derivatives -/

noncomputable section

open TopologicalSpace Langlands.RealReductive
open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.TraceFormula.Ordinary

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) {Z : Subgroup G} {ζ : Z →* Circle}

open Arch

theorem IsEquivariant.left {f : smooth R} (hf : IsEquivariant Z ζ f.val)
    (X : R.lieAlgebra) : IsEquivariant Z ζ (left R X f).val := by
  intro z x
  change deriv (fun t : ℝ => f.val (z.val * x * R.exp (t • X))) 0 =
    _ * deriv (fun t : ℝ => f.val (x * R.exp (t • X))) 0
  simp only [mul_assoc, hf z, deriv_const_mul_field]

theorem IsEquivariant.right (hZ : Z ≤ Subgroup.center G)
    {f : smooth R} (hf : IsEquivariant Z ζ f.val) (X : R.lieAlgebra) :
    IsEquivariant Z ζ (right R X f).val := by
  intro z x
  change deriv (fun t : ℝ => f.val (R.exp (t • X) * (z.val * x))) 0 =
    _ * deriv (fun t : ℝ => f.val (R.exp (t • X) * x)) 0
  have he (t : ℝ) : R.exp (t • X) * (z.val * x) = z.val * (R.exp (t • X) * x) := by
    rw [← mul_assoc, (Subgroup.mem_center_iff.mp (hZ z.property)) _, mul_assoc]
  simp only [he, hf z, deriv_const_mul_field]

theorem IsEquivariant.mixed (hZ : Z ≤ Subgroup.center G)
    {f : smooth R} (hf : IsEquivariant Z ζ f.val) (p : Words R) :
    IsEquivariant Z ζ (Arch.mixed R p f).val := by
  obtain ⟨l, r⟩ := p
  induction l with
  | cons X xs ih => exact ih.left R X
  | nil =>
    induction r with
    | nil => exact hf
    | cons X xs ih => exact ih.right R hZ X

variable (Z ζ)

/-- On compact tests, the continuous function given by a mixed derivative. -/
def archCompactDerivative (p : Words R) : (archCompact R Z ζ).Tests →L[ℂ] C(G, ℂ) := by
  let j : (archCompact R Z ζ).Tests →ₗ[ℂ] C(G, ℂ) :=
    (derivative R p).comp (Submodule.inclusion
      (show archCompactFunctions R Z ζ ≤ smooth R from fun _ h => h.1))
  refine ⟨j, ((archCompact R Z ζ).continuous_iff j).mpr ?_⟩
  refine iSup_le fun C => coinduced_le_iff_le_induced.mpr ?_
  erw [induced_compose]
  let M := archCompactFunctions R Z ζ ⊓ supportedOver Z C
  have h : M ≤ smooth R := fun _ hf => hf.1.1
  have hD : smoothTopology R ≤ induced (derivative R p) inferInstance := iInf_le _ p
  have hj := induced_mono (g := Submodule.inclusion h) hD
  rw [induced_compose] at hj
  exact hj

theorem continuous_archCompact_eval (g : G) :
    Continuous fun f : (archCompact R Z ζ).Tests => f g :=
  (show Continuous fun h : C(G, ℂ) => h g from continuous_eval_const g).comp
    (archCompactDerivative R Z ζ ([], [])).continuous

theorem continuous_archHecke_eval (g : G) :
    Continuous fun f : (archHecke R Z ζ).Tests => f g :=
  (continuous_archCompact_eval R Z ζ g).comp (archHeckeInclusion R Z ζ).continuous

instance archCompact_t2 : T2Space (archCompact R Z ζ).Tests :=
  .of_injective_continuous (f := (archCompact R Z ζ).values)
    (fun _ _ h => TestModel.ext fun g => congrFun h g)
    (continuous_pi (continuous_archCompact_eval R Z ζ))

instance archHecke_t2 : T2Space (archHecke R Z ζ).Tests :=
  .of_injective_continuous (archHeckeInclusion_injective R Z ζ)
    (archHeckeInclusion R Z ζ).continuous

end Langlands.TraceFormula.Ordinary
