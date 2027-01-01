import Langlands.Theta.FourierWeil.FiniteMaslov

/-! # Symplectic transport and the projective Weil operators -/

noncomputable section

namespace Langlands.Theta.FourierWeil

open Langlands.Witt Langlands.HeisenbergGroup
open Langlands.LinearMap.BilinForm (isometryGroup)

universe u

variable {k V : Type u} [Field k] [Invertible (2 : k)] [AddCommGroup V] [Module k V]
  {η : LinearMap.BilinForm k V} {ψ : AddChar k ℂ} {L M N : Submodule k V}

/-- The map `A_g` between induced models, by precomposition with the inverse. -/
def transport (ψ : AddChar k ℂ) (g : isometryGroup η) (L : Submodule k V) :
    lagrangianEquivariantSubmodule η ψ L ≃ₗ[ℂ]
      lagrangianEquivariantSubmodule η ψ (translate g L) where
  toFun f := ⟨fun z => f.val (g.val.symm z), by
    rintro _ ⟨a, ha, rfl⟩ z
    obtain ⟨w, rfl⟩ := g.val.surjective z
    change f.val (g.val.symm (g.val a + g.val w)) =
      ψ (⅟2 * η (g.val w) (g.val a)) * f.val (g.val.symm (g.val w))
    rw [← map_add, g.val.symm_apply_apply, g.val.symm_apply_apply, g.property]
    exact f.property a ha w⟩
  invFun f := ⟨fun z => f.val (g.val z), by
    intro a ha w
    change f.val (g.val (a + w)) = ψ (⅟2 * η w a) * f.val (g.val w)
    rw [map_add, ← g.property w a]
    exact f.property (g.val a) ⟨a, ha, rfl⟩ (g.val w)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := Subtype.ext (funext fun z => congrArg f.val (g.val.symm_apply_apply z))
  right_inv f := Subtype.ext (funext fun z => congrArg f.val (g.val.apply_symm_apply z))

theorem transport_apply (g : isometryGroup η) (f : lagrangianEquivariantSubmodule η ψ L)
    (z : V) : (transport ψ g L f).val z = f.val (g.val.symm z) := rfl

theorem transport_heis (ha : η.IsAlt) (g : isometryGroup η) (x : HeisenbergGroup η)
    (f : lagrangianEquivariantSubmodule η ψ L) :
    transport ψ g L (heis ha ψ L x f) =
      heis ha ψ (translate g L) (isometryAction η g x) (transport ψ g L f) := by
  ext z
  obtain ⟨w, rfl⟩ := g.val.surjective z
  simp only [transport_apply, heis_apply, isometryAction_apply, g.val.symm_apply_apply,
    Langlands.LinearMap.BilinForm.isometryGroup_apply, map_add]

omit [Invertible (2 : k)] in
theorem card_translate (g : isometryGroup η) (L : Submodule k V) :
    Nat.card (translate g L) = Nat.card L :=
  Nat.card_congr (g.val.submoduleMap L).toEquiv.symm

omit [Invertible (2 : k)] in
theorem weight_translate (g : isometryGroup η) (M L : Submodule k V) :
    weight (translate g M) (translate g L) = weight M L := by
  have e : translate g M ⊓ translate g L = translate g (M ⊓ L) :=
    (Submodule.map_inf g.val.toLinearMap g.val.injective).symm
  rw [weight, weight, e, card_translate, card_translate]

variable [Finite V]

theorem transport_unitary (g : isometryGroup η) (f f' : lagrangianEquivariantSubmodule η ψ L) :
    modelPair (transport ψ g L f) (transport ψ g L f') = modelPair f f' := by
  let _ := Fintype.ofFinite V
  rw [modelPair, modelPair, card_translate, ambientPair_eq, ambientPair_eq]
  congr 1
  exact Fintype.sum_equiv g.val.symm.toEquiv _ _ (fun _ => rfl)

theorem transport_fourier (ha : η.IsAlt) (hM : IsLagrangian η M) (g : isometryGroup η)
    (f : lagrangianEquivariantSubmodule η ψ L) :
    transport ψ g M (fourier ha ψ hM L f) =
      fourier ha ψ (hM.translate g) (translate g L) (transport ψ g L f) := by
  let _ := Fintype.ofFinite M
  let _ := Fintype.ofFinite (translate g M)
  ext z
  obtain ⟨w, rfl⟩ := g.val.surjective z
  rw [transport_apply, g.val.symm_apply_apply, fourier_val, fourier_val, weight_translate,
    Pi.smul_apply, Pi.smul_apply, raw_apply, raw_apply]
  congr 1
  refine Fintype.sum_equiv (g.val.submoduleMap M).toEquiv _ _ fun a => ?_
  change ψ (⅟2 * η a w) * f.val (a + w) =
    ψ (⅟2 * η (g.val a) (g.val w)) * f.val (g.val.symm (g.val a + g.val w))
  rw [g.property, ← map_add, g.val.symm_apply_apply]

/-- `R_g` transports to `gL` and returns by the Fourier operator. -/
def rotation (ha : η.IsAlt) (ψ : AddChar k ℂ) (hL : IsLagrangian η L) (g : isometryGroup η) :
    Module.End ℂ (lagrangianEquivariantSubmodule η ψ L) :=
  (fourier ha ψ hL (translate g L)).comp (transport ψ g L).toLinearMap

theorem rotation_apply (ha : η.IsAlt) (hL : IsLagrangian η L) (g : isometryGroup η)
    (f : lagrangianEquivariantSubmodule η ψ L) :
    rotation ha ψ hL g f = fourier ha ψ hL (translate g L) (transport ψ g L f) := rfl

private theorem fourier_congr (ha : η.IsAlt) (hL : IsLagrangian η L)
    {f : lagrangianEquivariantSubmodule η ψ M} {f' : lagrangianEquivariantSubmodule η ψ N}
    (e : M = N) (hf : f.val = f'.val) : fourier ha ψ hL M f = fourier ha ψ hL N f' := by
  subst N
  rw [Subtype.ext hf]

@[simp] theorem rotation_one (ha : η.IsAlt) (ψ : AddChar k ℂ) (hL : IsLagrangian η L) :
    rotation ha ψ hL 1 = 1 := by
  apply LinearMap.ext
  intro f
  exact (fourier_congr ha hL (f := transport ψ 1 L f) (f' := f) (translate_one η L) rfl).trans
    (fourier_self ha hL f)

theorem rotation_heis (ha : η.IsAlt) (hL : IsLagrangian η L) (g : isometryGroup η)
    (x : HeisenbergGroup η) (f : lagrangianEquivariantSubmodule η ψ L) :
    rotation ha ψ hL g (heis ha ψ L x f) =
      heis ha ψ L (isometryAction η g x) (rotation ha ψ hL g f) := by
  rw [rotation_apply, transport_heis, fourier_heis, rotation_apply]

/-- The isomorphism underlying the projective operator. -/
def rotationEquiv (ha : η.IsAlt) (hψ : ψ ≠ 1) (hL : IsLagrangian η L) (g : isometryGroup η) :
    lagrangianEquivariantSubmodule η ψ L ≃ₗ[ℂ] lagrangianEquivariantSubmodule η ψ L :=
  (transport ψ g L).trans (fourierEquiv ha hψ (hL.translate g) hL)

theorem rotationEquiv_apply (ha : η.IsAlt) (hψ : ψ ≠ 1) (hL : IsLagrangian η L)
    (g : isometryGroup η) (f : lagrangianEquivariantSubmodule η ψ L) :
    rotationEquiv ha hψ hL g f = rotation ha ψ hL g f := rfl

variable [Finite k]

theorem rotation_unitary (ha : η.IsAlt) (hψ : ψ ≠ 1) (hL : IsLagrangian η L)
    (g : isometryGroup η) (f f' : lagrangianEquivariantSubmodule η ψ L) :
    modelPair (rotation ha ψ hL g f) (rotation ha ψ hL g f') = modelPair f f' := by
  rw [rotation_apply, rotation_apply, fourier_unitary ha hψ (hL.translate g) hL, transport_unitary]

theorem rotation_mul (ha : η.IsAlt) (hψ : ψ ≠ 1) (hL : IsLagrangian η L)
    (g h : isometryGroup η) (f : lagrangianEquivariantSubmodule η ψ L) :
    rotation ha ψ hL g (rotation ha ψ hL h f) =
      (WittGauss.gammaTilde hψ (.ofAdd (relativeIndex η L g h)) : ℂ) •
        rotation ha ψ hL (g * h) f := by
  rw [rotation_apply, rotation_apply, transport_fourier,
    fourier_comp ha hψ hL (hL.translate g) ((hL.translate h).translate g), rotation_apply]
  congr 1
  · rw [maslovPhase, relativeIndex, translate_mul]
  · exact fourier_congr ha hL (translate_mul g h L).symm rfl

end Langlands.Theta.FourierWeil
