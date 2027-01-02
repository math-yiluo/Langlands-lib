import Langlands.Stabilization.StandardModel.WhittakerTwist

/-! # Whittaker normalization of the Eisenstein diagram in general position -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.RankinSelbergGlobal
  Langlands.Global.RankinSelbergGlobal.Unfolding

namespace Langlands.Stabilization.StandardModel
universe u v h
open WhittakerTwist
namespace WhittakerEisenstein

variable {F : Type u} [Field F] [NumberField F] {r : ℕ}
  {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- Invariance at the identity for the automorphic Whittaker coefficient. -/
def Preserves (ψ : AddChar (Adeles F) ℂ) (τ : Points F (r + 1) ≃* Points F (r + 1)) : Prop :=
  ∀ f, Rational F r f → whittaker F r ψ (f ∘ τ) 1 = whittaker F r ψ f 1

/-- The two induction actions are indexed by the same Hecke tests, the second
one twisted. `E` and `D` are the Eisenstein maps at the parameter and its
negative reverse. `I` is the normalized induction isomorphism. -/
structure Regular (H : Type h) (ψ : AddChar (Adeles F) ℂ)
    (τ : Points F (r + 1) ≃* Points F (r + 1))
    (E D : V →ₗ[ℂ] (Points F (r + 1) → ℂ)) (I : V ≃ₗ[ℂ] V) where
  act : H → Module.End ℂ V
  twisted : H → Module.End ℂ V
  target : H → (Points F (r + 1) → ℂ) → (Points F (r + 1) → ℂ)
  irreducible : ∀ W : Submodule ℂ V, (∀ a, ∀ w ∈ W, twisted a w ∈ W) → W = ⊥ ∨ W = ⊤
  rational : ∀ v, Rational F r (E v)
  constantTerms : ∀ v, ∃ w, D w = E v ∘ τ
  pullback : ∀ a v, E (act a v) ∘ τ = target a (E v ∘ τ)
  eisenstein : ∀ a w, D (twisted a w) = target a (D w)
  induction : ∀ a v, I (act a v) = twisted a (I v)
  omega : V →ₗ[ℂ] ℂ
  omegaDual : V →ₗ[ℂ] ℂ
  nonzero : ∃ v, omega v ≠ 0
  unfoldE : ∀ v, whittaker F r ψ (E v) 1 = omega v
  unfoldD : ∀ w, whittaker F r ψ (D w) 1 = omegaDual w
  normalized : ∀ v, omegaDual (I v) = omega v

end WhittakerEisenstein
open WhittakerEisenstein

def WhittakerEisensteinStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {r : ℕ}
    {V : Type v} [AddCommGroup V] [Module ℂ V] {H : Type h}
    {ψ : AddChar (Adeles F) ℂ} {τ : Points F (r + 1) ≃* Points F (r + 1)}
    {E D : V →ₗ[ℂ] (Points F (r + 1) → ℂ)} {I : V ≃ₗ[ℂ] V},
    Preserves ψ τ → Regular H ψ τ E D I → ∀ v, E v ∘ τ = D (I v)

end Langlands.Stabilization.StandardModel
