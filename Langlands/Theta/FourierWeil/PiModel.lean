import Langlands.Theta.FourierWeil.PiSymplectic
import Langlands.Theta.FourierWeil.FiniteTransport
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-! # Tensor products of finite Lagrangian models -/

noncomputable section

namespace Langlands.Theta.FourierWeil

open Langlands.Witt Langlands.HeisenbergGroup PiTensorProduct
open Langlands.LinearMap.BilinForm (isometryGroup)
open scoped TensorProduct

universe u

variable {ι : Type} [Fintype ι] {k : Type u} [Field k] {V : ι → Type u}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  (η : ∀ i, LinearMap.BilinForm k (V i)) (ψ : AddChar k ℂ) (L M : ∀ i, Submodule k (V i))

private theorem char_sum (f : ι → k) : ψ (∑ i, f i) = ∏ i, ψ (f i) := by
  change ψ.toMonoidHom (Multiplicative.ofAdd (∑ i, f i)) = _
  rw [ofAdd_sum, map_prod]
  rfl

theorem card_piSubspace : Nat.card (Submodule.pi Set.univ L) = ∏ i, Nat.card (L i) :=
  (Nat.card_congr (piSubspaceEquiv L).toEquiv).trans Nat.card_pi

theorem weight_pi : weight (Submodule.pi Set.univ M) (Submodule.pi Set.univ L) =
    ∏ i, weight (M i) (L i) := by
  have h : Submodule.pi Set.univ M ⊓ Submodule.pi Set.univ L =
      Submodule.pi Set.univ (fun i => M i ⊓ L i) := by
    ext x
    exact ⟨fun h i hi => ⟨h.1 i hi, h.2 i hi⟩,
      fun h => ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩⟩
  simp only [weight, h, card_piSubspace, Nat.cast_prod, ← Finset.prod_mul_distrib,
    Finset.prod_inv_distrib]
  rw [Real.sqrt_prod _ (by intros; positivity)]

variable [Invertible (2 : k)]

/-- Multiply equivariant functions on the separate spaces to obtain a function on the sum. -/
def piModel : MultilinearMap ℂ (fun i => lagrangianEquivariantSubmodule (η i) ψ (L i))
    (lagrangianEquivariantSubmodule (piPairing η) ψ (Submodule.pi Set.univ L)) := by
  let P : MultilinearMap ℂ (fun i => lagrangianEquivariantSubmodule (η i) ψ (L i))
      ((∀ i, V i) → ℂ) := MultilinearMap.pi fun x =>
    (MultilinearMap.mkPiAlgebra ℂ ι ℂ).compLinearMap fun i =>
      (LinearMap.proj (x i)).comp (lagrangianEquivariantSubmodule (η i) ψ (L i)).subtype
  refine P.codRestrict _ fun f a ha z => ?_
  change (∏ i, (f i).val (a i + z i)) = ψ (⅟2 * piPairing η z a) * ∏ i, (f i).val (z i)
  rw [piPairing_apply, Finset.mul_sum, char_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (f i).property (a i) (ha i (Set.mem_univ i)) (z i)

variable {η ψ L M}

theorem piModel_apply (f : ∀ i, lagrangianEquivariantSubmodule (η i) ψ (L i)) (x : ∀ i, V i) :
    (piModel η ψ L f).val x = ∏ i, (f i).val (x i) := rfl

theorem heis_piModel (ha : ∀ i, (η i).IsAlt) (g : ∀ i, HeisenbergGroup (η i))
    (f : ∀ i, lagrangianEquivariantSubmodule (η i) ψ (L i)) :
    heis (piPairing_isAlt ha) ψ _ (piHeisenberg η g) (piModel η ψ L f) =
      piModel η ψ L (fun i => heis (ha i) ψ (L i) (g i) (f i)) := by
  apply Subtype.ext
  funext x
  simp only [heis_apply, piModel_apply, piPairing_apply, Finset.mul_sum,
    Finset.prod_mul_distrib]
  rw [char_sum, show (piHeisenberg η g).cen = ∑ i, (g i).cen from rfl, char_sum]
  rfl

variable [∀ i, Finite (V i)]

theorem modelPair_piModel (f g : ∀ i, lagrangianEquivariantSubmodule (η i) ψ (L i)) :
    modelPair (piModel η ψ L f) (piModel η ψ L g) = ∏ i, modelPair (f i) (g i) := by
  classical
  let _ : ∀ i, Fintype (V i) := fun i => Fintype.ofFinite _
  simp only [modelPair, card_piSubspace, Nat.cast_prod, ambientPair_eq, piModel_apply,
    map_prod, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

theorem raw_pi (η : ∀ i, LinearMap.BilinForm k (V i)) (ψ : AddChar k ℂ)
    (M : ∀ i, Submodule k (V i)) (f : ∀ i, V i → ℂ) (z : ∀ i, V i) :
    raw (piPairing η) ψ (Submodule.pi Set.univ M) (fun x => ∏ i, f i (x i)) z =
      ∏ i, raw (η i) ψ (M i) (f i) (z i) := by
  classical
  let _ : ∀ i, Fintype (M i) := fun i => Fintype.ofFinite _
  let _ := Fintype.ofFinite (Submodule.pi Set.univ M)
  simp only [raw_apply]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (piSubspaceEquiv M).toEquiv _ _ fun b => ?_
  rw [piPairing_apply, Finset.mul_sum, char_sum, Finset.prod_mul_distrib]
  rfl

theorem fourier_piModel (ha : ∀ i, (η i).IsAlt) (hM : ∀ i, IsLagrangian (η i) (M i))
    (f : ∀ i, lagrangianEquivariantSubmodule (η i) ψ (L i)) :
    fourier (piPairing_isAlt ha) ψ (piPairing_isLagrangian hM) _ (piModel η ψ L f) =
      piModel η ψ M (fun i => fourier (ha i) ψ (hM i) (L i) (f i)) := by
  apply Subtype.ext
  funext x
  simp only [fourier_val, piModel_apply, Pi.smul_apply, smul_eq_mul, weight_pi,
    Complex.ofReal_prod, Finset.prod_mul_distrib]
  exact congrArg _ (raw_pi η ψ M (fun i => (f i).val) x)

theorem rotation_piModel (ha : ∀ i, (η i).IsAlt) (hL : ∀ i, IsLagrangian (η i) (L i))
    (g : ∀ i, isometryGroup (η i)) (f : ∀ i, lagrangianEquivariantSubmodule (η i) ψ (L i)) :
    rotation (piPairing_isAlt ha) ψ (piPairing_isLagrangian hL) (piIsometry η g)
        (piModel η ψ L f) = piModel η ψ L (fun i => rotation (ha i) ψ (hL i) (g i) (f i)) := by
  simp only [rotation_apply]
  refine Eq.trans ?_ (fourier_piModel ha hL (fun i => transport ψ (g i) (L i) (f i)))
  apply Subtype.ext
  rw [fourier_val, fourier_val, congrArg (weight (Submodule.pi Set.univ L)) (pi_translate η g L)]
  rfl

section Projection

variable {W : Type u} [AddCommGroup W] [Module k W] [Finite W]
  {B : LinearMap.BilinForm k W} {A : Submodule k W}

/-- Average over `A` to project all functions onto the equivariant model. -/
def modelProjection (ha : B.IsAlt) (ψ : AddChar k ℂ) (hA : IsLagrangian B A) :
    (W → ℂ) →ₗ[ℂ] lagrangianEquivariantSubmodule B ψ A :=
  (weight A A : ℂ) • (raw B ψ A).codRestrict _ (raw_equivariant ha hA)

theorem modelProjection_val (ha : B.IsAlt) (ψ : AddChar k ℂ) (hA : IsLagrangian B A)
    (f : W → ℂ) : (modelProjection ha ψ hA f).val = (weight A A : ℂ) • raw B ψ A f := rfl

theorem modelProjection_retract (ha : B.IsAlt) (hA : IsLagrangian B A)
    (f : lagrangianEquivariantSubmodule B ψ A) : modelProjection ha ψ hA f.val = f :=
  fourier_self ha hA f

end Projection

/-- In the tensor basis of delta functions the coordinates are indexed by the full product. -/
def piFunctions (V : ι → Type u) [∀ i, Finite (V i)] :
    (⨂[ℂ] i, V i → ℂ) ≃ₗ[ℂ] ((∀ i, V i) → ℂ) :=
  (Basis.piTensorProduct (fun i => Pi.basisFun ℂ (V i))).equivFun

omit [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] in
theorem piFunctions_tprod (f : ∀ i, V i → ℂ) :
    piFunctions V (tprod ℂ f) = fun x => ∏ i, f i (x i) := by
  funext x
  simp only [piFunctions, Module.Basis.equivFun_apply,
    Basis.piTensorProduct_repr_tprod_apply, Pi.basisFun_repr]

variable (ha : ∀ i, (η i).IsAlt) (hL : ∀ i, IsLagrangian (η i) (L i))

theorem modelProjection_pi (f : ∀ i, V i → ℂ) :
    modelProjection (piPairing_isAlt ha) ψ (piPairing_isLagrangian hL)
      (piFunctions V (tprod ℂ f)) =
      piModel η ψ L (fun i => modelProjection (ha i) ψ (hL i) (f i)) := by
  apply Subtype.ext
  funext x
  simp only [modelProjection_val, piFunctions_tprod, piModel_apply, Pi.smul_apply,
    smul_eq_mul, weight_pi, Complex.ofReal_prod, Finset.prod_mul_distrib, raw_pi]

theorem piModel_bijective (ψ : AddChar k ℂ) (ha : ∀ i, (η i).IsAlt)
    (hL : ∀ i, IsLagrangian (η i) (L i)) : Function.Bijective (lift (piModel η ψ L)) := by
  let P := PiTensorProduct.map (fun i => modelProjection (ha i) ψ (hL i))
  let I := PiTensorProduct.map (fun i => (lagrangianEquivariantSubmodule (η i) ψ (L i)).subtype)
  let J := (lagrangianEquivariantSubmodule (piPairing η) ψ (Submodule.pi Set.univ L)).subtype
  let Q := modelProjection (piPairing_isAlt ha) ψ (piPairing_isLagrangian hL)
  have hI : P.comp I = LinearMap.id := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro f
    simp only [P, I, LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, map_tprod,
      Submodule.subtype_apply, modelProjection_retract, LinearMap.id_apply]
  have hJ : J.comp (lift (piModel η ψ L)) = (piFunctions V).toLinearMap.comp I := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro f
    simp only [I, LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, map_tprod,
      LinearEquiv.coe_coe, piFunctions_tprod, lift.tprod]
    rfl
  have hQ : Q.comp (piFunctions V).toLinearMap = (lift (piModel η ψ L)).comp P := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro f
    simp only [P, Q, LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, map_tprod,
      LinearEquiv.coe_coe, lift.tprod]
    exact modelProjection_pi ha hL f
  constructor
  · intro x y h
    have e : I x = I y := (piFunctions V).injective (by
      change ((piFunctions V).toLinearMap.comp I) x = ((piFunctions V).toLinearMap.comp I) y
      rw [← hJ, LinearMap.comp_apply, LinearMap.comp_apply, h])
    have hxy : (P.comp I) x = (P.comp I) y := congrArg P e
    rwa [hI, LinearMap.id_apply, LinearMap.id_apply] at hxy
  · intro f
    obtain ⟨x, hx⟩ := (piFunctions V).surjective f.val
    refine ⟨P x, ?_⟩
    change ((lift (piModel η ψ L)).comp P) x = _
    rw [← hQ, LinearMap.comp_apply, LinearEquiv.coe_coe, hx]
    exact modelProjection_retract _ _ _

/-- The tensor product model on an orthogonal sum with the product Lagrangian. -/
def piModelEquiv (ψ : AddChar k ℂ) (ha : ∀ i, (η i).IsAlt)
    (hL : ∀ i, IsLagrangian (η i) (L i)) :
    (⨂[ℂ] i, lagrangianEquivariantSubmodule (η i) ψ (L i)) ≃ₗ[ℂ]
      lagrangianEquivariantSubmodule (piPairing η) ψ (Submodule.pi Set.univ L) :=
  LinearEquiv.ofBijective _ (piModel_bijective ψ ha hL)

theorem piModelEquiv_tprod (f : ∀ i, lagrangianEquivariantSubmodule (η i) ψ (L i)) :
    piModelEquiv ψ ha hL (tprod ℂ f) = piModel η ψ L f :=
  lift.tprod f

end Langlands.Theta.FourierWeil
