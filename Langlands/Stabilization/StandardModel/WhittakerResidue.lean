import Langlands.Global.GeneralLinearResidualIntervalParameters
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.Basic

/-! # Paired residue schemes for the Eisenstein diagram -/

noncomputable section
set_option autoImplicit false
open Filter Topology Langlands.Global.GeneralLinearResidual

namespace Langlands.Stabilization.StandardModel
universe u v
namespace WhittakerResidue

abbrev Exponent (n : ℕ) := Fin n → ℂ

def dual {n : ℕ} (z : Exponent n) : Exponent n := fun i => -z i.rev

def rho (n : ℕ) : Exponent n := fun i => intervalExponent n i

/-- A finite sum of regularized limits. Each approach can encode a different
order of taking residues. The weight includes the coefficient of the summand. -/
structure Scheme (n k : ℕ) where
  path : Fin k → Filter (Exponent n)
  nontrivial : ∀ j, (path j).NeBot
  approach : ∀ j, path j ≤ 𝓝 (rho n)
  weight : Fin k → Exponent n → ℂ

variable {n k : ℕ} {G : Type u} {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- Each summand has the indicated regularized values on constant sections. -/
def HasValues (p : Fin k → Filter (Exponent n)) (w : Fin k → Exponent n → ℂ)
    (E : Exponent n → V →ₗ[ℂ] (G → ℂ)) (B : V →ₗ[ℂ] (G → ℂ)) : Prop :=
  ∃ R : Fin k → V →ₗ[ℂ] (G → ℂ), (∀ j v x,
    Tendsto (fun z => w j z * E z v x) (p j) (𝓝 (R j v x))) ∧
    ∀ v x, ∑ j, R j v x = B v x

/-- Use the same residue realization for the scheme and its negative reverse. -/
def Paired (A : Scheme n k) (E : Exponent n → V →ₗ[ℂ] (G → ℂ))
    (B : V →ₗ[ℂ] (G → ℂ)) : Prop :=
  HasValues A.path A.weight E B ∧
  HasValues (fun j => (A.path j).map dual) (fun j => A.weight j ∘ dual) E B

/-- Near the segment point each moving section is a finite sum of constant
sections with scalar coefficients continuous at that point. -/
def FiniteVariation (I : Exponent n → V ≃ₗ[ℂ] V) : Prop :=
  ∀ v, ∃ (m : ℕ) (b : Fin m → V) (c : Fin m → Exponent n → ℂ),
    (∀ i, ContinuousAt (c i) (rho n)) ∧ ∀ᶠ z in 𝓝 (rho n), I z v = ∑ i, c i z • b i

end WhittakerResidue
open WhittakerResidue

def WhittakerResidueStatement : Prop :=
  ∀ {n k : ℕ} (A : Scheme n k), dual (rho n) = rho n ∧
    (∀ j, (A.path j).map dual ≤ 𝓝 (rho n)) ∧
    ∀ {G : Type u} {V : Type v} [AddCommGroup V] [Module ℂ V]
      (τ : G → G) (E : Exponent n → V →ₗ[ℂ] (G → ℂ)) (I : Exponent n → V ≃ₗ[ℂ] V)
      (B : V →ₗ[ℂ] (G → ℂ)), Paired A E B → FiniteVariation I →
      (∀ j, ∀ᶠ z in A.path j, ∀ v, E z v ∘ τ = E (dual z) (I z v)) →
      ∀ v, B v ∘ τ = B (I (rho n) v)

end Langlands.Stabilization.StandardModel
