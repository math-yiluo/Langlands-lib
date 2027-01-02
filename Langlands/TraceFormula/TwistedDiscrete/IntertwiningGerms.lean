import Langlands.TraceFormula.TwistedDiscrete.CompatibleFan
import Langlands.TraceFormula.TwistedDiscrete.OrderedIntertwiners

/-! Reduction from the functional equations of intertwiners to a compatible family. -/

noncomputable section
set_option autoImplicit false

open Module Filter
open scoped Topology

namespace Langlands.TraceFormula.TwistedDiscrete

open ProjectedWalls

namespace IntertwiningGerms

variable {H ι Par I : Type*} [AddCommGroup H] [Module ℝ H]
    {E : Par → Type*} [∀ Q, NormedAddCommGroup (E Q)] [∀ Q, NormedSpace ℂ (E Q)]
    (v : ι → H) (M : ∀ Q R, (H →ₗ[ℝ] ℂ) → E R →L[ℂ] E Q)
    (Φ : ι → ∀ Q R, ℂ → E R →L[ℂ] E Q) (z : H →ₗ[ℝ] ℂ)

/-- Holomorphic functional equations around a regular spectral parameter. -/
structure RegularAt [Fintype I] (d : Basis I ℝ H) (pos : Par → ι → Prop) : Prop where
  analytic : ∀ Q R, AnalyticAt ℂ (fun x : I → ℂ => M Q R (z + d.constr ℝ x)) 0
  diagonal : ∀ Q, M Q Q z = 1
  composition : ∀ Q R T, ∀ᶠ x : I → ℂ in 𝓝 0,
    (M Q R (z + d.constr ℝ x)).comp (M R T (z + d.constr ℝ x)) = M Q T (z + d.constr ℝ x)
  adjacent : ∀ a Q R, Adjacent pos a Q R → AnalyticAt ℂ (Φ a Q R) (z (v a)) ∧
    ∀ᶠ x : I → ℂ in 𝓝 0, M Q R (z + d.constr ℝ x) = Φ a Q R ((z + d.constr ℝ x) (v a))

/-- All unshifted operators, with the target written first. -/
def atPoint (Q R : Par) : E R →L[ℂ] E Q := M Q R z

/-- The chamber family based at `P`. -/
def family (P Q : Par) (Λ : H →ₗ[ℝ] ℂ) : E P →L[ℂ] E P :=
  (M P Q z).comp (M Q P (z + Λ))

/-- The adjacent ratio on the base block in its single shifted variable. -/
def ratio (P : Par) (a : ι) (Q R : Par) (s : ℂ) : E P →L[ℂ] E P :=
  (M P Q z).comp ((Φ a Q R (z (v a) + s)).comp (M R P z))

/-- Derivative with respect to the argument of the one-variable operator. -/
def delta (a : ι) (Q R : Par) : E R →L[ℂ] E Q := deriv (Φ a Q R) (z (v a))

end IntertwiningGerms

open IntertwiningGerms

/-- Compatibility, normalization of the directional derivative and its transport to `P`. -/
def IntertwiningGermsStatement : Prop :=
  ∀ {H ι Par I : Type*} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [Fintype I]
    {E : Par → Type*} [∀ Q, NormedAddCommGroup (E Q)] [∀ Q, NormedSpace ℂ (E Q)]
    [∀ Q, FiniteDimensional ℂ (E Q)] (v : ι → H)
    (M : ∀ Q R, (H →ₗ[ℝ] ℂ) → E R →L[ℂ] E Q)
    (Φ : ι → ∀ Q R, ℂ → E R →L[ℂ] E Q) (z : H →ₗ[ℝ] ℂ)
    (d : Basis I ℝ H) (pos : Par → ι → Prop) (P : Par), RegularAt v M Φ z d pos →
    CompatibleFan.Compatible v d pos (family M z P) (ratio v M Φ z P) ∧
    (∀ Q R T, (M Q R z).comp (M R T z) = M Q T z) ∧
    ∀ a Q R, Adjacent pos a Q R →
      HasDerivAt (ratio v M Φ z P a Q R)
        ((M P Q z).comp ((delta v Φ z a Q R).comp (M R P z))) 0 ∧
      ∀ ω : H →ₗ[ℝ] ℂ, ω (v a) = 1 →
        HasDerivAt (fun s : ℂ => M Q R (z + s • ω)) (delta v Φ z a Q R) 0

end Langlands.TraceFormula.TwistedDiscrete
