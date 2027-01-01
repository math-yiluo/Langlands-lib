import Langlands.Theta.FourierWeil.FiniteTransport
import Langlands.LinearAlgebra.Witt.MaslovExtension
import Mathlib.GroupTheory.SemidirectProduct

/-! # Genuine finite Fourier–Heisenberg–Weil representations -/

noncomputable section

namespace Langlands.Theta.FourierWeil

open Langlands.Witt Langlands.HeisenbergGroup WittGauss
open Langlands.LinearMap.BilinForm (isometryGroup)
open NormalizedTwoCocycle.Extension (projection)
open SemidirectProduct (inl inr)
open scoped ComplexConjugate
attribute [local instance] Langlands.trivialCoefficientAction

universe u v

variable {k V : Type u} [Field k] [Invertible (2 : k)] [AddCommGroup V] [Module k V]
  {η : LinearMap.BilinForm k V} {ψ : AddChar k ℂ} {L : Submodule k V}

section Semidirect

variable {G : Type v} [Group G] (p : G →* isometryGroup η)

/-- The group acting on the induced model, written with the normal factor first. -/
abbrev Jacobi := HeisenbergGroup η ⋊[(isometryAction η).comp p] G

variable (ha : η.IsAlt) (R : Representation ℂ G (lagrangianEquivariantSubmodule η ψ L))
  (cov : ∀ (x : G) (y : HeisenbergGroup η) (f : lagrangianEquivariantSubmodule η ψ L),
    R x (heis ha ψ L y f) = heis ha ψ L (isometryAction η (p x) y) (R x f))

/-- Combine a covariant action with the Heisenberg representation. -/
def withHeis : Representation ℂ (Jacobi p) (lagrangianEquivariantSubmodule η ψ L) where
  toFun x := heis ha ψ L x.left * R x.right
  map_one' := by simp
  map_mul' x y := by
    have h : R x.right * heis ha ψ L y.left =
        heis ha ψ L (isometryAction η (p x.right) y.left) * R x.right :=
      LinearMap.ext (cov x.right y.left)
    rw [SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_mul, map_mul,
      MonoidHom.comp_apply, mul_assoc, mul_assoc, ← mul_assoc (R x.right), h, mul_assoc]

@[simp] theorem withHeis_inl (y : HeisenbergGroup η) :
    withHeis p ha R cov (inl y) = heis ha ψ L y := by
  change heis ha ψ L y * R 1 = _
  rw [map_one, mul_one]

@[simp] theorem withHeis_inr (x : G) : withHeis p ha R cov (inr x) = R x := by
  change heis ha ψ L 1 * R x = _
  rw [map_one, one_mul]

theorem withHeis_ordered (x : G) (y : HeisenbergGroup η) :
    withHeis p ha R cov (inr x * inl y) = R x * heis ha ψ L y := by
  rw [map_mul, withHeis_inl, withHeis_inr]

end Semidirect

variable [Finite V]

theorem modelPair_circle (z : Circle) (f f' : lagrangianEquivariantSubmodule η ψ L) :
    modelPair ((z : ℂ) • f) ((z : ℂ) • f') = modelPair f f' := by
  change (Nat.card L : ℂ)⁻¹ * ambientPair ((z : ℂ) • f.val) ((z : ℂ) • f'.val) = _
  rw [ambientPair_smul_left, ambientPair_smul_right, ← mul_assoc (z : ℂ),
    ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]
  rfl

variable [Finite k] (hτ : MaslovIdentities.{u}) (ha : η.IsAlt) (hn : η.Nondegenerate)
  (hψ : ψ ≠ 1) (hL : IsLagrangian η L) {A : Type v} [CommGroup A]
  (χ : Multiplicative (QW k) →* A) (ρ : A →* Circle) (fact : ρ.comp χ = gammaTilde hψ)

/-- Linearization of the projective operators on the relative extension. -/
def relativeWeil : Representation ℂ (RelativeExtension hτ ha hn hL χ)
    (lagrangianEquivariantSubmodule η ψ L) where
  toFun x := (ρ x.left : ℂ) • rotation ha ψ hL x.right
  map_one' := by simp
  map_mul' x y := by
    have ef (w : Multiplicative (QW k)) : ρ (χ w) = gammaTilde hψ w := DFunLike.congr_fun fact w
    apply LinearMap.ext
    intro f
    rw [relative_mul_left, NormalizedTwoCocycle.Extension.mul_right, map_mul, map_mul, ef,
      Circle.coe_mul, Circle.coe_mul, LinearMap.smul_apply, Module.End.mul_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, map_smul, rotation_mul ha hψ hL,
      smul_smul, smul_smul, mul_assoc]

theorem relativeWeil_apply (x : RelativeExtension hτ ha hn hL χ)
    (f : lagrangianEquivariantSubmodule η ψ L) :
    relativeWeil hτ ha hn hψ hL χ ρ fact x f = (ρ x.left : ℂ) • rotation ha ψ hL x.right f := rfl

theorem relativeWeil_heis (x : RelativeExtension hτ ha hn hL χ) (y : HeisenbergGroup η)
    (f : lagrangianEquivariantSubmodule η ψ L) :
    relativeWeil hτ ha hn hψ hL χ ρ fact x (heis ha ψ L y f) =
      heis ha ψ L (isometryAction η x.right y) (relativeWeil hτ ha hn hψ hL χ ρ fact x f) := by
  rw [relativeWeil_apply, rotation_heis, relativeWeil_apply, map_smul]

/-- Relative Fourier–Heisenberg–Weil representation, in coordinates with `H` first. -/
def relativeFourierWeil : Representation ℂ
    (Jacobi (projection (CentralTwoCocycle.map (relativeCocycle hτ ha hn hL) χ)))
    (lagrangianEquivariantSubmodule η ψ L) :=
  withHeis _ ha (relativeWeil hτ ha hn hψ hL χ ρ fact) (by
    intro x y f
    rw [NormalizedTwoCocycle.Extension.projection_apply]
    exact relativeWeil_heis hτ ha hn hψ hL χ ρ fact x y f)

/-- The order of the two factors here gives the operator in Definition A.8.4. -/
theorem relativeFourierWeil_ordered (x : RelativeExtension hτ ha hn hL χ) (y : HeisenbergGroup η)
    (f : lagrangianEquivariantSubmodule η ψ L) :
    relativeFourierWeil hτ ha hn hψ hL χ ρ fact (inr x * inl y) f =
      (ρ x.left : ℂ) • rotation ha ψ hL x.right (heis ha ψ L y f) := by
  rw [relativeFourierWeil, withHeis_ordered]
  rfl

@[simp] theorem relativeFourierWeil_inl (y : HeisenbergGroup η) :
    relativeFourierWeil hτ ha hn hψ hL χ ρ fact (inl y) = heis ha ψ L y := by
  rw [relativeFourierWeil, withHeis_inl]

@[simp] theorem relativeFourierWeil_inr (x : RelativeExtension hτ ha hn hL χ) :
    relativeFourierWeil hτ ha hn hψ hL χ ρ fact (inr x) =
      relativeWeil hτ ha hn hψ hL χ ρ fact x := by
  rw [relativeFourierWeil, withHeis_inr]

theorem relativeWeil_central (a : A) (f : lagrangianEquivariantSubmodule η ψ L) :
    relativeWeil hτ ha hn hψ hL χ ρ fact (NormalizedTwoCocycle.Extension.inl _ a) f =
      (ρ a : ℂ) • f := by
  simp [relativeWeil_apply]

theorem relativeFourierWeil_unitary
    (x : Jacobi (projection (CentralTwoCocycle.map (relativeCocycle hτ ha hn hL) χ)))
    (f f' : lagrangianEquivariantSubmodule η ψ L) :
    modelPair (relativeFourierWeil hτ ha hn hψ hL χ ρ fact x f)
      (relativeFourierWeil hτ ha hn hψ hL χ ρ fact x f') = modelPair f f' := by
  change modelPair (heis ha ψ L x.left (relativeWeil hτ ha hn hψ hL χ ρ fact x.right f))
    (heis ha ψ L x.left (relativeWeil hτ ha hn hψ hL χ ρ fact x.right f')) = _
  rw [heis_unitary, relativeWeil_apply, relativeWeil_apply, modelPair_circle, rotation_unitary ha hψ]

end Langlands.Theta.FourierWeil
