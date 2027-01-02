import Langlands.LinearAlgebra.Witt.SymplecticCharactersStatement
import Langlands.Theta.FourierWeil.FiniteFixed
import Langlands.Theta.FourierWeil.FiniteRepresentation
import Langlands.Theta.WeilIndex.WittRoots
import Mathlib.LinearAlgebra.Determinant
import Mathlib.GroupTheory.GroupAction.FixingSubgroup

/-! # Determinant normalization of the finite linear Weil representation -/

noncomputable section

namespace Langlands.Theta.FourierWeil

open Langlands.Witt Langlands.HeisenbergGroup WittGauss Module
open Langlands.LinearMap.BilinForm (isometryGroup)

universe u

variable {k V : Type u} [Field k] [Invertible (2 : k)] [AddCommGroup V] [Module k V]
  [Finite k] [Finite V] {η : LinearMap.BilinForm k V} {ψ : AddChar k ℂ} {L : Submodule k V}
  (ha : η.IsAlt) (hn : η.Nondegenerate) (hψ : ψ ≠ 1) (hL : IsLagrangian η L)

theorem gammaTilde_fourth (w : Multiplicative (QW k)) :
    (gammaTilde hψ w : ℂ) ^ 4 = 1 := by
  change Circle.coeHom (gamma (half_ne_one hψ) w) ^ 4 = 1
  rw [← map_pow, gamma_fourth, map_one]

include hψ in
theorem det_rotation_mul (g h : isometryGroup η) :
    LinearMap.det (rotation ha ψ hL g) * LinearMap.det (rotation ha ψ hL h) =
    (gammaTilde hψ (.ofAdd (relativeIndex η L g h)) : ℂ) ^
      finrank ℂ (lagrangianEquivariantSubmodule η ψ L) *
        LinearMap.det (rotation ha ψ hL (g * h)) := by
  have e : rotation ha ψ hL g * rotation ha ψ hL h =
      (gammaTilde hψ (.ofAdd (relativeIndex η L g h)) : ℂ) • rotation ha ψ hL (g * h) :=
    LinearMap.ext (rotation_mul ha hψ hL g h)
  rw [← map_mul, e, LinearMap.det_smul]

/-- The fourth power of the rotation determinant is a character. -/
def detFourth : isometryGroup η →* ℂ where
  toFun g := LinearMap.det (rotation ha ψ hL g) ^ 4
  map_one' := by rw [rotation_one, map_one, one_pow]
  map_mul' g h := by
    rw [← mul_pow, det_rotation_mul ha hψ hL, mul_pow, pow_right_comm _ _ 4,
      gammaTilde_fourth, one_pow, one_mul]

/-- The correcting scalar for the projective rotation. -/
def linearScalar (ha : η.IsAlt) (ψ : AddChar k ℂ) (hL : IsLagrangian η L)
    (g : isometryGroup η) : ℂ :=
  LinearMap.det (rotation ha ψ hL g) ^ (3 * finrank ℂ (lagrangianEquivariantSubmodule η ψ L))

omit [Finite k] in
@[simp] theorem linearScalar_one (ψ : AddChar k ℂ) : linearScalar ha ψ hL 1 = 1 := by
  rw [linearScalar, rotation_one, map_one, one_pow]

private theorem odd_exponent {d : ℕ} (hd : Odd d) {z : ℂ} (hz : z ^ 4 = 1) :
    (z ^ d) ^ (3 * d) * z = 1 := by
  obtain ⟨n, rfl⟩ := hd
  rw [← pow_mul, ← pow_succ, show (2 * n + 1) * (3 * (2 * n + 1)) + 1 =
      4 * (3 * n ^ 2 + 3 * n + 1) by ring, pow_mul, hz, one_pow]

theorem linearScalar_mul (g h : isometryGroup η) :
    linearScalar ha ψ hL (g * h) = linearScalar ha ψ hL g * linearScalar ha ψ hL h *
      (gammaTilde hψ (.ofAdd (relativeIndex η L g h)) : ℂ) := by
  simp only [linearScalar]
  rw [← mul_pow, det_rotation_mul ha hψ hL, mul_pow, mul_comm (_ ^ _ : ℂ), mul_assoc,
    odd_exponent (model_finrank_odd ha hL ψ) (gammaTilde_fourth hψ _), mul_one]

/-- A linear representation on the finite model, with the determinant correction. -/
def linearWeil : Representation ℂ (isometryGroup η) (lagrangianEquivariantSubmodule η ψ L) where
  toFun g := linearScalar ha ψ hL g • rotation ha ψ hL g
  map_one' := by rw [linearScalar_one, one_smul, rotation_one]
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    rw [linearScalar_mul ha hψ hL, LinearMap.smul_apply, End.mul_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, map_smul, rotation_mul ha hψ hL, smul_smul, smul_smul, mul_assoc]

theorem linearWeil_apply (g : isometryGroup η) (f : lagrangianEquivariantSubmodule η ψ L) :
    linearWeil ha hψ hL g f = linearScalar ha ψ hL g • rotation ha ψ hL g f := rfl

theorem linearWeil_heis (g : isometryGroup η) (x : HeisenbergGroup η)
    (f : lagrangianEquivariantSubmodule η ψ L) :
    linearWeil ha hψ hL g (heis ha ψ L x f) =
      heis ha ψ L (isometryAction η g x) (linearWeil ha hψ hL g f) := by
  rw [linearWeil_apply, rotation_heis, linearWeil_apply, map_smul]

/-- The finite linear Weil action with the given Heisenberg action. -/
def linearJacobi : Representation ℂ (Jacobi (MonoidHom.id (isometryGroup η)))
    (lagrangianEquivariantSubmodule η ψ L) :=
  withHeis _ ha (linearWeil ha hψ hL) (linearWeil_heis ha hψ hL)

theorem linearJacobi_apply (x : Jacobi (MonoidHom.id (isometryGroup η)))
    (f : lagrangianEquivariantSubmodule η ψ L) :
    linearJacobi ha hψ hL x f = heis ha ψ L x.left (linearWeil ha hψ hL x.right f) := rfl

include hn hψ in
theorem linearScalar_fourth (hS : SymplecticCharacters.{u,0}) (g : isometryGroup η) :
    linearScalar ha ψ hL g ^ 4 = 1 := by
  let χ := (detFourth ha hψ hL).toHomUnits
  have hc : χ g ^ 3 = 1 := by
    by_cases h : χ = 1
    · simp [h]
    exact (hS k V η ha hn ℂˣ χ h).2.2.1 g
  have he : (LinearMap.det (rotation ha ψ hL g) ^ 4) ^ 3 = 1 := by
    change (χ g : ℂ) ^ 3 = 1
    rw [← Units.val_pow_eq_pow_val, hc, Units.val_one]
  rw [linearScalar, pow_right_comm, pow_mul, he, one_pow]

/-- The pointwise stabilizer of the Lagrangian. -/
abbrev pointwise (η : LinearMap.BilinForm k V) (L : Submodule k V) :=
  fixingSubgroup (isometryGroup η) (L : Set V)

omit [Finite k] [Finite V] [Invertible (2 : k)] in
theorem mem_pointwise {g : isometryGroup η} :
    g ∈ pointwise η L ↔ ∀ x ∈ L, g.val x = x := mem_fixingSubgroup_iff _

omit [Finite k] [Finite V] [Invertible (2 : k)] in
theorem pointwise_translate {g : isometryGroup η} (hg : g ∈ pointwise η L) :
    translate g L = L := by
  ext x
  constructor
  · rintro ⟨a, h, rfl⟩
    change g.val a ∈ L
    rwa [mem_pointwise.mp hg a h]
  · exact fun h => ⟨x, h, mem_pointwise.mp hg x h⟩

omit [Finite k] [Finite V] [Invertible (2 : k)] in
include hL in
theorem pointwise_sub_mem {g : isometryGroup η} (hg : g ∈ pointwise η L) (x : V) :
    g.val x - x ∈ L := by
  rw [← hL]
  intro a h
  have e := g.property a x
  rw [mem_pointwise.mp hg a h] at e
  rw [map_sub, e, sub_self]

omit [Finite k] [Finite V] [Invertible (2 : k)] in
include hL in
theorem pointwise_pow_card {g : isometryGroup η} (hg : g ∈ pointwise η L) :
    g ^ Nat.card (V ⧸ L) = 1 := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro z
  have hpow (n : ℕ) : (g ^ n).val z = z + n • (g.val z - z) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      change g.val ((g ^ n).val z) = _
      rw [ih, map_add, map_nsmul, mem_pointwise.mp hg _ (pointwise_sub_mem hL hg z), succ_nsmul]
      abel
  have hz : Nat.card (V ⧸ L) • z ∈ L := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change L.mkQ _ = 0
    rw [map_nsmul, card_nsmul_eq_zero']
  rw [hpow, smul_sub, ← map_nsmul, mem_pointwise.mp hg _ hz, sub_self, add_zero]
  rfl

omit [Finite k] in
theorem rotation_pow_stable (ψ : AddChar k ℂ) {g : isometryGroup η} (hg : translate g L = L)
    (n : ℕ) : rotation ha ψ hL g ^ n = rotation ha ψ hL (g ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, rotation_one]
  | succ n ih =>
    have hgn : translate (g ^ n) L = L := by
      clear ih
      induction n with
      | zero => rw [pow_zero, translate_one]
      | succ m hm => rw [pow_succ, translate_mul, hg, hm]
    rw [pow_succ, ih, pow_succ]
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext z
    rw [End.mul_apply, rotation_stable_apply ha hL _ hgn, rotation_stable_apply ha hL _ hg,
      rotation_stable_apply ha hL _ (by rw [translate_mul, hg, hgn])]
    rfl

omit [Finite k] in
theorem linearScalar_pointwise (ψ : AddChar k ℂ) {g : isometryGroup η} (hg : g ∈ pointwise η L) :
    linearScalar ha ψ hL g = 1 := by
  rw [linearScalar, model_finrank ha hL, mul_comm 3, pow_mul, ← map_pow,
    rotation_pow_stable ha hL ψ (pointwise_translate hg), pointwise_pow_card hL hg,
    rotation_one, map_one, one_pow]

theorem linearWeil_pointwise {g : isometryGroup η} (hg : g ∈ pointwise η L) :
    linearWeil ha hψ hL g = rotation ha ψ hL g := by
  apply LinearMap.ext
  intro f
  rw [linearWeil_apply, linearScalar_pointwise ha hL ψ hg, one_smul]

theorem linearWeil_fixed {g : isometryGroup η} (hg : g ∈ pointwise η L)
    {f : lagrangianEquivariantSubmodule η ψ L} (hf : f ∈ lagrangianFixed ha ψ L) :
    linearWeil ha hψ hL g f = f := by
  rw [linearWeil_pointwise ha hψ hL hg, fixed_eq_originVector ha hψ hL f hf, map_smul,
    rotation_originVector ha hL ψ _ (pointwise_translate hg)]

end Langlands.Theta.FourierWeil
