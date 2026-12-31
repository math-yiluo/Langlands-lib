import Langlands.LinearAlgebra.Witt.MaslovOrbit
import Langlands.Theta.Heisenberg.Intertwiner

/-! # Fourier intertwiners in the finite induced model -/

noncomputable section

namespace Langlands.Theta.FourierWeil

open Langlands.Witt Langlands.HeisenbergGroup

universe u

variable {k V : Type u} [Field k] [Invertible (2 : k)] [AddCommGroup V] [Module k V]
  {η : LinearMap.BilinForm k V} {ψ : AddChar k ℂ} {L M : Submodule k V}

/-- Right translation on the induced model, including the central character. -/
def heis (ha : η.IsAlt) (ψ : AddChar k ℂ) (L : Submodule k V) :
    Representation ℂ (HeisenbergGroup η) (lagrangianEquivariantSubmodule η ψ L) where
  toFun x := (regular η ψ x).restrict fun _ hf => isLagrangianEquivariant_regular ha hf x
  map_one' := by
    ext f z
    change regular η ψ 1 f.val z = f.val z
    rw [map_one]
    rfl
  map_mul' x y := by
    ext f z
    change regular η ψ (x * y) f.val z = regular η ψ x (regular η ψ y f.val) z
    rw [map_mul]
    rfl

theorem heis_apply (ha : η.IsAlt) (x : HeisenbergGroup η)
    (f : lagrangianEquivariantSubmodule η ψ L) (z : V) :
    (heis ha ψ L x f).val z = ψ x.cen * (ψ (⅟2 * η z x.vec) * f.val (z + x.vec)) := rfl

theorem heis_central (ha : η.IsAlt) (t : k) (f : lagrangianEquivariantSubmodule η ψ L) :
    heis ha ψ L (central t) f = ψ t • f := by
  ext z
  simp [heis_apply]

section Finite

variable [Finite V]

/-- Sum over all representatives in the target subspace, before normalization. -/
def raw (η : LinearMap.BilinForm k V) (ψ : AddChar k ℂ) (M : Submodule k V) :
    Module.End ℂ (V → ℂ) :=
  letI := Fintype.ofFinite M
  { toFun := fun f z => ∑ b : M, lagrangianIntegrand η ψ M f z b
    map_add' := by
      intro f g
      ext z
      simp [lagrangianIntegrand, mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro c f
      ext z
      simp [lagrangianIntegrand, Finset.mul_sum, mul_left_comm c] }

theorem raw_apply (η : LinearMap.BilinForm k V) (ψ : AddChar k ℂ) (M : Submodule k V)
    [fm : Fintype M] (f : V → ℂ) (z : V) :
    raw η ψ M f z = ∑ b : M, ψ (⅟2 * η b z) * f (b + z) := by
  rw [Subsingleton.elim fm (Fintype.ofFinite M)]
  rfl

theorem raw_equivariant (ha : η.IsAlt) (hM : IsLagrangian η M) (f : V → ℂ) :
    IsLagrangianEquivariant η ψ M (raw η ψ M f) := by
  let _ := Fintype.ofFinite M
  intro a haM z
  rw [raw_apply, raw_apply, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight (⟨a, haM⟩ : M)) _ _ fun b => ?_
  simp only [Equiv.coe_addRight, Submodule.coe_add, add_assoc, ← mul_assoc,
    ← AddChar.map_add_eq_mul]
  rw [map_add, hM.pair_eq_zero b.property haM, zero_add, map_add η, LinearMap.add_apply,
    mul_add, ← ha.neg_eq z a]
  ring_nf

theorem raw_regular (η : LinearMap.BilinForm k V) (ψ : AddChar k ℂ) (M : Submodule k V)
    (x : HeisenbergGroup η) (f : V → ℂ) :
    raw η ψ M (regular η ψ x f) = regular η ψ x (raw η ψ M f) := by
  let _ := Fintype.ofFinite M
  ext z
  simp only [raw_apply, regular_apply, LinearMap.smul_apply, Pi.smul_apply,
    regularFun_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [map_add, LinearMap.add_apply, mul_add, AddChar.map_add_eq_mul, add_assoc]
  ring

/-- Counting measure normalization for the sum over the whole target `M`. -/
def weight (M L : Submodule k V) : ℝ :=
  (Real.sqrt ((Nat.card M : ℝ) * Nat.card ↥(M ⊓ L)))⁻¹

/-- The finite Fourier operator from `L` to `M` with counting quotient measures. -/
def fourier (ha : η.IsAlt) (ψ : AddChar k ℂ) (hM : IsLagrangian η M) (L : Submodule k V) :
    lagrangianEquivariantSubmodule η ψ L →ₗ[ℂ] lagrangianEquivariantSubmodule η ψ M :=
  (weight M L : ℂ) • ((raw η ψ M).comp (lagrangianEquivariantSubmodule η ψ L).subtype).codRestrict
    _ (fun f => raw_equivariant ha hM f.val)

theorem fourier_val (ha : η.IsAlt) (hM : IsLagrangian η M)
    (f : lagrangianEquivariantSubmodule η ψ L) :
    (fourier ha ψ hM L f).val = (weight M L : ℂ) • raw η ψ M f.val := rfl

theorem fourier_heis (ha : η.IsAlt) (hM : IsLagrangian η M) (x : HeisenbergGroup η)
    (f : lagrangianEquivariantSubmodule η ψ L) :
    fourier ha ψ hM L (heis ha ψ L x f) = heis ha ψ M x (fourier ha ψ hM L f) := by
  apply Subtype.ext
  change (weight M L : ℂ) • raw η ψ M (regular η ψ x f.val) =
    regular η ψ x ((weight M L : ℂ) • raw η ψ M f.val)
  rw [raw_regular, map_smul]

theorem raw_self (ha : η.IsAlt) (f : lagrangianEquivariantSubmodule η ψ L) :
    raw η ψ L f.val = (Nat.card L : ℂ) • f.val := by
  let _ := Fintype.ofFinite L
  ext z
  rw [raw_apply]
  have ht (b : L) : ψ (⅟2 * η b z) * f.val (b + z) = f.val z := by
    have hf : IsLagrangianEquivariant η ψ L f.val := f.property
    rw [hf _ b.property, ← mul_assoc, ← AddChar.map_add_eq_mul, ← mul_add,
      ← ha.neg_eq b.val z, add_neg_cancel, mul_zero, AddChar.map_zero_eq_one, one_mul]
  simp only [ht, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Pi.smul_apply,
    smul_eq_mul, Nat.card_eq_fintype_card]

theorem fourier_self (ha : η.IsAlt) (hL : IsLagrangian η L)
    (f : lagrangianEquivariantSubmodule η ψ L) : fourier ha ψ hL L f = f := by
  apply Subtype.ext
  have h : (Nat.card L : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [fourier_val, raw_self ha, smul_smul, weight, inf_idem, ← sq, Real.sqrt_sq (by positivity)]
  simp [h]

private def intersectionEquiv (M L : Submodule k V) : (L.comap M.subtype) ≃ ↥(M ⊓ L) where
  toFun b := ⟨b.val.val, b.val.property, b.property⟩
  invFun b := ⟨⟨b.val, b.property.1⟩, b.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Invertible (2 : k)] [Finite V] in
theorem card_target (M L : Submodule k V) :
    Nat.card M = Nat.card (M ⧸ L.comap M.subtype) * Nat.card ↥(M ⊓ L) := by
  rw [← Nat.card_congr (intersectionEquiv M L), ← Nat.card_prod]
  exact Nat.card_congr (AddSubgroup.addGroupEquivQuotientProdAddSubgroup
    (s := (L.comap M.subtype).toAddSubgroup))

theorem raw_quotient (ha : η.IsAlt) (hM : IsLagrangian η M)
    (f : lagrangianEquivariantSubmodule η ψ L) (z : V) [Fintype (M ⧸ L.comap M.subtype)] :
    raw η ψ M f.val z = (Nat.card ↥(M ⊓ L) : ℂ) *
      ∑ q, lagrangianIntegrandQ ha (fun _ ha' _ hb => hM.pair_eq_zero ha' hb) f z q := by
  let S := L.comap M.subtype
  let _ := Fintype.ofFinite M
  let _ := Fintype.ofFinite S
  let e : M ≃ (M ⧸ L.comap M.subtype) × S :=
    AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := S.toAddSubgroup)
  let g := lagrangianIntegrandQ ha (fun _ ha' _ hb => hM.pair_eq_zero ha' hb) f z
  rw [raw_apply]
  refine (Fintype.sum_equiv e _ (fun p => g p.1) fun _ => rfl).trans ?_
  rw [Fintype.sum_prod_type, ← Nat.card_congr (intersectionEquiv M L), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card, S, g]

theorem fourier_quotient (ha : η.IsAlt) (hM : IsLagrangian η M)
    (f : lagrangianEquivariantSubmodule η ψ L) (z : V) [Fintype (M ⧸ L.comap M.subtype)] :
    (fourier ha ψ hM L f).val z = (Real.sqrt (Nat.card (M ⧸ L.comap M.subtype)) : ℂ)⁻¹ *
      ∑ q, lagrangianIntegrandQ ha (fun _ ha' _ hb => hM.pair_eq_zero ha' hb) f z q := by
  have h : (Nat.card ↥(M ⊓ L) : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [fourier_val, Pi.smul_apply, smul_eq_mul, raw_quotient ha hM, ← mul_assoc, weight,
    card_target M L, Nat.cast_mul, mul_assoc (G := ℝ), ← sq, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]
  push_cast
  rw [mul_inv, mul_assoc _ _ (Nat.card ↥(M ⊓ L) : ℂ), inv_mul_cancel₀ h, mul_one]

end Finite

end Langlands.Theta.FourierWeil

end
