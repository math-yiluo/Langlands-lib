import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! # Formal combinations of characters and change of basis on compact types -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Spectral.TraceBasis

universe x t i j b d

variable {X : Type x} {T : Type t} {I : Type i} {J : Type j} {B : Type b} {D : Type d}
  (U : T → X → Prop) (φ : I → X → ℂ) (ψ : J → X → ℂ)

/-- Basis elements whose trace is nonzero on some test of type `t`. -/
def visible (t : T) : Set I := {i | ∃ f, U t f ∧ φ i f ≠ 0}

/-- Condition (iv) on a fixed pair of spectral labels. -/
def FiniteAtTypes (a : I → ℂ) : Prop :=
  ∀ t, {i | a i ≠ 0 ∧ i ∈ visible U φ t}.Finite

/-- The trace of the formal combination, used on tests of finite type. -/
def trace (a : I → ℂ) (f : X) : ℂ := ∑' i, a i * φ i f

/-- Coordinates of a single basis element after the finite change of basis. -/
def column (M : (I →₀ ℂ) ≃ₗ[ℂ] (J →₀ ℂ)) (i : I) : J →₀ ℂ := M (Finsupp.single i 1)

/-- The coordinate formula for arbitrary formal combinations. -/
def change (M : (I →₀ ℂ) ≃ₗ[ℂ] (J →₀ ℂ)) (a : I → ℂ) (j : J) : ℂ :=
  ∑' i, a i * column M i j

/-- The finite change of coordinates identifies the characters on tests. -/
def Represents (M : (I →₀ ℂ) ≃ₗ[ℂ] (J →₀ ℂ)) : Prop :=
  ∀ i f, φ i f = (column M i).sum fun j z => z * ψ j f

/-- A block decomposition such as the Bernstein decomposition. Each type sees
only finitely many blocks. Each block is detected by finitely many types. -/
structure Blocks (p : I → B) : Prop where
  finite : ∀ t, (p '' visible U φ t).Finite
  detect : ∀ b, ∃ s : Finset T, ∀ i, p i = b → ∃ t ∈ s, i ∈ visible U φ t

/-- Each output block receives contributions from finitely many input blocks.
In particular, a change within the same blocks has this property. -/
def FiniteSources (p : I → B) (q : J → D) (M : (I →₀ ℂ) ≃ₗ[ℂ] (J →₀ ℂ)) : Prop :=
  ∀ d, {b | ∃ i j, p i = b ∧ q j = d ∧ column M i j ≠ 0}.Finite

/-- Extension of a finite coordinate change to combinations finite on each
type. The two changes are inverse on these families and preserve their traces
on each test of finite type. -/
def ChangeStatement : Prop :=
  ∀ {X : Type x} {T : Type t} {I : Type i} {J : Type j} {B : Type b} {D : Type d}
    (U : T → X → Prop) (φ : I → X → ℂ) (ψ : J → X → ℂ)
    (p : I → B) (q : J → D) (M : (I →₀ ℂ) ≃ₗ[ℂ] (J →₀ ℂ)),
    Blocks U φ p → Blocks U ψ q → FiniteSources p q M → FiniteSources q p M.symm →
    Represents φ ψ M →
    ((∀ a : I → ℂ, FiniteAtTypes U φ a ↔ ∀ b, {i | a i ≠ 0 ∧ p i = b}.Finite) ∧
      (∀ c : J → ℂ, FiniteAtTypes U ψ c ↔ ∀ d, {j | c j ≠ 0 ∧ q j = d}.Finite) ∧
      (∀ a : I → ℂ, FiniteAtTypes U φ a →
        (∀ j, (Function.support fun i => a i * column M i j).Finite) ∧
        FiniteAtTypes U ψ (change M a) ∧ change M.symm (change M a) = a ∧
        ∀ t f, U t f → trace ψ (change M a) f = trace φ a f) ∧
      (∀ c : J → ℂ, FiniteAtTypes U ψ c →
        (∀ i, (Function.support fun j => c j * column M.symm j i).Finite) ∧
        FiniteAtTypes U φ (change M.symm c) ∧ change M (change M.symm c) = c ∧
        ∀ t f, U t f → trace φ (change M.symm c) f = trace ψ c f))

end Langlands.Stabilization.Spectral.TraceBasis
