import Langlands.TraceFormula.Ordinary.DiscreteLabels
import Langlands.TraceFormula.Ordinary.SpectralMeasure
import Langlands.TraceFormula.Ordinary.OutsideCoefficient

/-! # Discrete and outside weights on the relative twist spaces -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 2000000

open MeasureTheory Langlands.GMFamily
open scoped Classical RealInnerProductSpace

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level

open OutsideRatios OutsideEstimate

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType

universe w

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] (P : L.InducingFamilies.{0}) (t : ℝ)

/-- Realizations of the discrete local indices on the same central levels
as the inducing families. -/
structure GlobalLabels where
  component : ∀ M, DiscreteComponent.{w} F (B.group M).G
  central : ∀ M, (component M).A = (B.group M).A
  level : ∀ M, (component M).A.Level
  same : ∀ M, HEq (level M) (L.atLevi M)
  labels : ∀ M, (component M).LocalLabels t (level M)
  classes : ∀ M, ↥(P.disc M) ≃ ↥(labels M).disc
  represents : ∀ M ρ, HEq (classes M ρ).val ρ.val

namespace GlobalLabels

attribute [local instance] DiscreteComponent.haar

variable {P t} (C : GlobalLabels.{w} P t)

abbrev Spherical (M : S.Levi) := (C.component M).Spherical t (C.level M)

abbrev Fibre {M : S.Levi} (ρ : P.disc M) := (C.labels M).Fibre (C.classes M ρ)

def discrete (M : S.Levi) (ρ : P.disc M) : ℂ :=
  (C.labels M).weighted (C.classes M ρ) (fun _ => 1)

theorem discrete_eq (M : S.Levi) (ρ : P.disc M) :
    C.discrete M ρ = ∑' σ : C.Fibre ρ, (C.component M).data.aDisc σ.val.val.val :=
  (C.labels M).weighted_one _

/-- Collection of the component expansion on exactly the index set used
by the diagonal of the spectral measure. -/
theorem discrete_expansion (M : S.Levi) (f : (C.level M).space)
    (he : (C.component M).Estimated t ((C.level M).lift f))
    (tr : (C.level M).Unitary.{0} → ℂ)
    (htr : ∀ σ : C.Spherical M, σ.val.val.character (C.component M).dg
      ((C.level M).lift f).val = tr ((C.labels M).inside σ)) :
    HasSum (fun ρ : P.disc M => C.discrete M ρ * tr (C.classes M ρ).val)
      ((C.component M).discreteAt t (C.level M) f) :=
  (C.classes M).hasSum_iff.mpr ((C.labels M).local_expansion f he tr htr)

end GlobalLabels

variable {P t} (C : GlobalLabels.{w} P t)

/-- Root coordinates, positive adjoint weights, and identifications of
the relative axes with the imaginary parameter spaces of the ratios. -/
structure OutsideData where
  E : Type
  [normed : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  [measurable : MeasurableSpace E]
  [borel : BorelSpace E]
  R : Finset E
  roots : IsRootSet R
  a : S.Levi → Submodule ℝ E
  levi : ∀ M, IsLeviSpace R (a M)
  above : ∀ {M N : S.Levi}, M ≤ N → a N ∈ leviSpaces R (a M)
  positive : S.Levi → Finset E
  parabolic : ∀ M, positive M ∈ parabolics R (a M)
  adjoint : ∀ M, ↥(positive M) → Satake.Weight (C.labels M).U
  products : ∀ M (σ : C.Spherical M), Satake.FiniteOrder (adjoint M) ((C.labels M).outside σ)
  parameter : ∀ {M N : S.Levi} (h : M ≤ N), L.RelativeTwists h ≃ᵐ ↥(a M ⊓ (a N)ᗮ)
  continuous : ∀ {M N : S.Levi} (h : M ≤ N), Continuous (parameter h)
  continuous_inv : ∀ {M N : S.Levi} (h : M ≤ N), Continuous (parameter h).symm
  additive : ∀ {M N : S.Levi} (h : M ≤ N) ξ ψ,
    parameter h (ξ * ψ) = parameter h ξ + parameter h ψ
  haar : ∀ {M N : S.Levi} (h : M ≤ N), ((P.axis h).map (parameter h)).IsAddHaarMeasure

namespace OutsideData

attribute [local instance] normed inner finite measurable borel

variable {C} (D : OutsideData C) {M N : S.Levi}

/-- The outside factor for a spherical global class as an analytic function
in the chosen vector coordinates. -/
def ratio (M N : S.Levi) (σ : C.Spherical M) : ↥(D.a M ⊓ (D.a N)ᗮ) → ℂ :=
  Satake.r D.R (D.a M) (D.adjoint M) ((C.labels M).outside σ) (D.products M σ) (D.a N)

theorem estimate (h : M ≤ N) (σ : C.Spherical M) : AnalyticEstimate (D.ratio M N σ) :=
  Satake.estimate D.roots (D.levi M) (D.parabolic M) (D.products M σ) (D.above h)

/-- Individual summand of the outside sum in (3.12). -/
def term (h : M ≤ N) (σ : C.Spherical M) (ξ : L.RelativeTwists h) : ℂ :=
  (C.component M).data.aDisc σ.val.val * D.ratio M N σ (D.parameter h ξ)

theorem term_self (σ : C.Spherical M) (ξ : L.RelativeTwists (le_refl M)) :
    D.term (le_refl M) σ ξ = (C.component M).data.aDisc σ.val.val := by
  rw [term, ratio, Satake.r_self D.roots (D.levi M) (D.parabolic M) (D.products M σ),
    Pi.one_apply, mul_one]

theorem integrable_term (h : M ≤ N) (σ : C.Spherical M) (g : L.RelativeTwists h → ℂ)
    (hg : StronglyMeasurable g)
    (hd : ∀ n : ℕ, ∃ K : ℝ, ∀ ξ, ‖g ξ‖ * (1 + ‖D.parameter h ξ‖) ^ n ≤ K) :
    Integrable (fun ξ => D.term h σ ξ * g ξ) (P.axis h) := by
  have := D.haar h
  have hi := (D.estimate h σ).integrable_mul ((P.axis h).map (D.parameter h))
    (hg.comp_measurable (D.parameter h).symm.measurable).aestronglyMeasurable (by
      intro n
      obtain ⟨K, hK⟩ := hd n
      exact ⟨K, fun x => by simpa using hK ((D.parameter h).symm x)⟩)
  have hj := hi.comp_measurable (D.parameter h).measurable
  simpa only [term, Function.comp_def, MeasurableEquiv.symm_apply_apply, mul_assoc] using
    hj.const_mul ((C.component M).data.aDisc σ.val.val)

/-- The outside sum over the global labels above a given local class. -/
def weight (h : M ≤ N) (ρ : P.disc M) (ξ : L.RelativeTwists h) : ℂ :=
  ∑' σ : C.Fibre ρ, D.term h σ.val ξ

theorem weight_self (ρ : P.disc M) (ξ : L.RelativeTwists (le_refl M)) :
    D.weight (le_refl M) ρ ξ = C.discrete M ρ := by
  simp only [weight, term_self, GlobalLabels.discrete_eq]

open Langlands.Analysis.OperatorIdeals

/-- Interchange on one orbit under an absolute estimate across the
outside labels. The individual integrability follows from rapid decay. -/
theorem integral_weight (h : M ≤ N) (ρ : P.disc M) [Countable (C.Fibre ρ)]
    (g : L.RelativeTwists h → ℂ) (hg : StronglyMeasurable g)
    (hd : ∀ n : ℕ, ∃ K : ℝ, ∀ ξ, ‖g ξ‖ * (1 + ‖D.parameter h ξ‖) ^ n ≤ K)
    (hs : Summable (fun σ : C.Fibre ρ => ∫ ξ, ‖D.term h σ.val ξ * g ξ‖ ∂P.axis h)) :
    Integrable (fun ξ => D.weight h ρ ξ * g ξ) (P.axis h) ∧
    HasSum (fun σ : C.Fibre ρ => ∫ ξ, D.term h σ.val ξ * g ξ ∂P.axis h)
      (∫ ξ, D.weight h ρ ξ * g ξ ∂P.axis h) := by
  have hi (σ : C.Fibre ρ) := D.integrable_term h σ.val g hg hd
  simp_rw [weight, ← tsum_mul_right]
  exact ⟨KernelDiagonal.integrable_tsum_of_summable_integral_norm hi hs,
    hasSum_integral_of_summable_integral_norm hi hs⟩

end OutsideData
end Langlands.TraceFormula.Ordinary.LeviInputs.Level
