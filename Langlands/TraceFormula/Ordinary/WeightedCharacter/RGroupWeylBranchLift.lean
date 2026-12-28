import Langlands.Representation.Induction.BinaryProductTensor
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Complex.Basic

/-! # Local choices of intertwiners from Weyl comparison tensors -/

noncomputable section

open scoped TensorProduct
open Langlands.Induction.BinaryTensor

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

universe u v w r s p q i j k

/-- A family of factored external equivalences admits first factors with
locally continuous evaluated coefficients, provided the evaluated product
coefficients are continuous and both tests detect the base fiber. -/
def WeylBranchLiftStatement : Prop :=
  ∀ (G : Type u) [Group G] (Z : Type k) [TopologicalSpace Z] (o : Z)
    (V : Z → Type v) (W : Z → Type w) (X : Z → Type r) (Y : Z → Type s)
    [∀ t, AddCommGroup (V t)] [∀ t, Module ℂ (V t)] [∀ t, Nontrivial (V t)]
    [∀ t, AddCommGroup (W t)] [∀ t, Module ℂ (W t)] [∀ t, Nontrivial (W t)]
    [∀ t, AddCommGroup (X t)] [∀ t, Module ℂ (X t)]
    [∀ t, AddCommGroup (Y t)] [∀ t, Module ℂ (Y t)]
    (ρ : ∀ t, Representation ℂ G (V t)) (σ : ∀ t, Representation ℂ G (W t))
    (ρ' : ∀ t, Representation ℂ G (X t)) (σ' : ∀ t, Representation ℂ G (Y t))
    (T : ∀ t, (external (ρ t) (σ t)).Equiv (external (ρ' t) (σ' t))),
    (∀ t, ∃ (f : V t →ₗ[ℂ] X t) (g : W t →ₗ[ℂ] Y t),
      ∀ v w, T t (v ⊗ₜ[ℂ] w) = f v ⊗ₜ[ℂ] g w) →
    ∀ (I : Type i) (J : Type j) (v : ∀ t, I → V t) (w : ∀ t, J → W t)
      (A : Type p) (B : Type q) [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
      (a : ∀ t, X t →ₗ[ℂ] A) (b : ∀ t, Y t →ₗ[ℂ] B),
    Function.Surjective (v o) → Function.Surjective (w o) → a o ≠ 0 → b o ≠ 0 →
    (∀ h l (φ : Module.Dual ℂ (A ⊗[ℂ] B)),
      Continuous fun t => φ (TensorProduct.map (a t) (b t) (T t (v t h ⊗ₜ[ℂ] w t l)))) →
    ∃ (U : ∀ t, (ρ t).Equiv (ρ' t)) (D : ∀ t, (σ t).Equiv (σ' t)) (S : Set Z),
      IsOpen S ∧ o ∈ S ∧ (∀ t x y, T t (x ⊗ₜ[ℂ] y) = U t x ⊗ₜ[ℂ] D t y) ∧
      (∀ h (φ : Module.Dual ℂ A), ContinuousOn (fun t => φ (a t (U t (v t h)))) S) ∧
      ∀ t (f : V t →ₗ[ℂ] X t) (g : W t →ₗ[ℂ] Y t),
        (∀ x y, T t (x ⊗ₜ[ℂ] y) = f x ⊗ₜ[ℂ] g y) →
        ∃ c : ℂˣ, ∀ x, U t x = (c : ℂ) • f x

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
