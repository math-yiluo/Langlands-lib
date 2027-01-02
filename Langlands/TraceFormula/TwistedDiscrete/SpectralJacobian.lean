import Langlands.TraceFormula.TwistedDiscrete.ProjectedWalls
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Spectral Haar measure in the dual projected coroot coordinates -/

noncomputable section
set_option autoImplicit false

open Module MeasureTheory

namespace Langlands.TraceFormula.TwistedDiscrete.SpectralJacobian

open TwistedCoroots ProjectedWalls

variable {H A ι V : Type*} [AddCommGroup H] [Module ℝ H] [AddCommGroup A] [Module ℝ A]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Submodule ℝ A} {t : Module.End ℝ A}
  {π : H →ₗ[ℝ] A} {v : ι → H}

/-- The real coordinates of the imaginary parameter in the dual basis. -/
def chart (e : V ≃ₗ[ℝ] Dual ℝ (A ⧸ relations S t)) (β : Tuples S t π v) :
    V ≃ₗ[ℝ] (Fin (degree S t) → ℝ) := e.trans (coordinates β.property)

/-- Haar mass of the unit cube for the reference dual basis. -/
def scale [MeasurableSpace V] (μ : Measure V)
    (e : V ≃ₗ[ℝ] Dual ℝ (A ⧸ relations S t))
    (b : Basis (Fin (degree S t)) ℝ (A ⧸ relations S t)) : ℝ :=
  (μ.map (e.trans (b.constr ℝ).symm)).real (Set.Icc 0 1)

/-- The Haar pushforward, dimension-zero normalization and comparison
of heights needed for the product estimate. -/
def Statement : Prop :=
  ∀ (H A ι V : Type*) [AddCommGroup H] [Module ℝ H] [AddCommGroup A] [Module ℝ A]
    [FiniteDimensional ℝ A] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (S : Submodule ℝ A) (t : Module.End ℝ A)
    (π : H →ₗ[ℝ] A) (v : ι → H) (μ : Measure V) [μ.IsAddHaarMeasure]
    (e : V ≃ₗ[ℝ] Dual ℝ (A ⧸ relations S t))
    (b : Basis (Fin (degree S t)) ℝ (A ⧸ relations S t)),
    0 < scale μ e b ∧
    (degree S t = 0 → μ = ENNReal.ofReal (scale μ e b) • Measure.dirac 0) ∧
    ∀ β : Tuples S t π v,
      0 < covolume S t π v b β ∧
      (degree S t = 0 → covolume S t π v b β = 1) ∧
      (∀ x i, chart e β x i = e x ((relations S t).mkQ (π (v (β.val i))))) ∧
      μ.map (chart e β) = ENNReal.ofReal (scale μ e b / covolume S t π v b β) • volume ∧
      ∃ C : ℝ, 0 < C ∧ ∀ (D : ℝ), 0 ≤ D → ∀ x : V,
        D + ‖chart e β x‖ ^ 2 ≤ C * (D + ‖x‖ ^ 2)

end Langlands.TraceFormula.TwistedDiscrete.SpectralJacobian
