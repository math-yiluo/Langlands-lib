import Langlands.TraceFormula.TwistedDiscrete.ProjectedWalls
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Data.List.OfFn

/-! The relative compatible-family identity in coordinates on the complex dual. -/

noncomputable section
set_option autoImplicit false

open Module Filter Classical
open scoped Topology

namespace Langlands.TraceFormula.TwistedDiscrete

open TwistedCoroots ProjectedWalls

namespace CompatibleFan

variable {H A ι Par C I E : Type*} [AddCommGroup H] [Module ℝ H] [AddCommGroup A]
    [Module ℝ A] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : Submodule ℝ A) (t : Module.End ℝ A) (π : H →ₗ[ℝ] A) (v : ι → H)

/-- Map from ordinary heights to the twisted quotient. -/
abbrev project : H →ₗ[ℝ] A ⧸ relations S t := (relations S t).mkQ.comp π

/-- The simplicial chambers of the arrangement on the dual of the quotient.
`r c` is an ordinary chamber whose closure contains the open induced chamber. -/
structure Induced (pos : Par → ι → Prop) (r : C → Par)
    (w : C → Basis (Fin (degree S t)) ℝ (A ⧸ relations S t)) : Prop where
  span : Submodule.span ℝ (Set.range (project S t π ∘ v)) = ⊤
  cone : ∀ c (x : Dual ℝ (A ⧸ relations S t)), (∀ i, 0 < x (w c i)) ↔
    ∀ a, project S t π (v a) ≠ 0 → x (project S t π (v a)) ≠ 0 ∧
      (pos (r c) a ↔ 0 < x (project S t π (v a)))
  cover : ∀ x : Dual ℝ (A ⧸ relations S t),
    (∀ a, project S t π (v a) ≠ 0 → x (project S t π (v a)) ≠ 0) →
    ∃! c, ∀ i, 0 < x (w c i)

/-- Ordinary adjacent ratios are analytic functions of a single coroot coordinate. -/
structure Compatible [Fintype I] (d : Basis I ℝ H) (pos : Par → ι → Prop)
    (F : Par → (H →ₗ[ℝ] ℂ) → E →L[ℂ] E)
    (B : ι → Par → Par → ℂ → E →L[ℂ] E) : Prop where
  unit : ∀ Q, F Q 0 = 1
  analytic : ∀ Q, AnalyticAt ℂ (fun z : I → ℂ => F Q (d.constr ℝ z)) 0
  ratio : ∀ a Q R, Adjacent pos a Q R → AnalyticAt ℂ (B a Q R) 0 ∧
    ∀ᶠ z : I → ℂ in 𝓝 0, F Q (d.constr ℝ z) =
      B a Q R (d.constr ℝ z (v a)) * F R (d.constr ℝ z)

variable (b : Basis (Fin (degree S t)) ℝ (A ⧸ relations S t))
    (w : C → Basis (Fin (degree S t)) ℝ (A ⧸ relations S t))

/-- Approach zero where all simplicial denominators are defined, including zero in rank zero. -/
def regular := 𝓝[{z : Fin (degree S t) → ℂ | ∀ c i, b.constr ℝ z (w c i) ≠ 0}] 0

/-- Chamber sum of the restricted family in the volume specified by `b`. -/
def chamberSum [Fintype C] (r : C → Par) (F : Par → (H →ₗ[ℝ] ℂ) → E →L[ℂ] E)
    (z : Fin (degree S t) → ℂ) : E →L[ℂ] E :=
  ∑ c, ((|b.det (w c)| : ℝ) / (∏ i, b.constr ℝ z (w c i) : ℂ)) •
    F (r c) ((b.constr ℝ z).comp (project S t π))

/-- One ordered product for each original, labelled tuple with independent projected images. -/
def derivativeSum [Fintype ι] (X : Choices S t π v Par)
    (B : ι → Par → Par → ℂ → E →L[ℂ] E) : E →L[ℂ] E :=
  ∑ β : Tuples S t π v, (covolume S t π v b β / (Nat.factorial (degree S t) : ℝ)) •
    (List.ofFn fun i => deriv (B (β.val i) (X β i).1 (X β i).2) 0).prod

end CompatibleFan

open CompatibleFan

/-- Relative compatible-family formula for an induced simplicial fan, in every degree. -/
def CompatibleFanStatement : Prop :=
  ∀ {H A ι Par C I E : Type*} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [Fintype C]
    [Fintype I] [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (S : Submodule ℝ A) (t : Module.End ℝ A) (π : H →ₗ[ℝ] A) (v : ι → H)
    (d : Basis I ℝ H) (b : Basis (Fin (degree S t)) ℝ (A ⧸ relations S t))
    (pos : Par → ι → Prop) (P : Par) (r : C → Par)
    (w : C → Basis (Fin (degree S t)) ℝ (A ⧸ relations S t))
    (F : Par → (H →ₗ[ℝ] ℂ) → E →L[ℂ] E) (B : ι → Par → Par → ℂ → E →L[ℂ] E),
    Chambers v pos P → Induced S t π v pos r w → Compatible v d pos F B →
    ∀ μ, GeneralPosition S t π v μ → ∀ X, Selects S t π v pos μ X →
      (regular S t b w).NeBot ∧
      Tendsto (chamberSum S t π b w r F) (regular S t b w)
        (𝓝 (derivativeSum S t π v b X B)) ∧
      (degree S t = 0 → derivativeSum S t π v b X B = 1)

end Langlands.TraceFormula.TwistedDiscrete
