import Langlands.Theta.FourierWeil.PiExtension
import Langlands.Theta.FourierWeil.PiModel

/-! # Orthogonal sums for the finite Fourier–Heisenberg–Weil representation -/

noncomputable section

namespace Langlands.Theta.FourierWeil

open Langlands.Witt Langlands.HeisenbergGroup WittGauss
open Langlands.LinearMap.BilinForm (isometryGroup)
open PiTensorProduct
open scoped TensorProduct
attribute [local instance] Langlands.trivialCoefficientAction

universe u v w

section Tensor

variable {ι : Type*} {G : ι → Type*} [∀ i, Monoid (G i)] {R : Type*} [CommSemiring R]
  {W : ι → Type*} [∀ i, AddCommMonoid (W i)] [∀ i, Module R (W i)]

/-- The tensor product of representations of separate monoids, as a representation of the product. -/
def externalTensor (ρ : ∀ i, Representation R (G i) (W i)) :
    Representation R (∀ i, G i) (⨂[R] i, W i) :=
  PiTensorProduct.mapMonoidHom.comp (MonoidHom.piMap ρ)

theorem externalTensor_tprod (ρ : ∀ i, Representation R (G i) (W i)) (x : ∀ i, G i)
    (f : ∀ i, W i) : externalTensor ρ x (tprod R f) = tprod R (fun i => ρ i (x i) (f i)) :=
  PiTensorProduct.map_tprod (fun i => ρ i (x i)) f

end Tensor

variable {ι : Type} [Fintype ι] {k : Type u} [Field k] [Invertible (2 : k)] {V : ι → Type u}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [Finite k] [∀ i, Finite (V i)]
  {η : ∀ i, LinearMap.BilinForm k (V i)} {L : ∀ i, Submodule k (V i)}
  {ψ : AddChar k ℂ} {hψ : ψ ≠ 1} (hτ : MaslovIdentities.{u})
  (ha : ∀ i, (η i).IsAlt) (hn : ∀ i, (η i).Nondegenerate)
  (D : ι → WeilFactor.{u,v} hψ) (E : WeilFactor.{u,w} hψ)
  (hL : ∀ i, IsLagrangian (η i) (L i))

theorem piCover_scalar (x : ∀ i, (D i).Cover hτ (ha i) (hn i)) :
    ((E.coords hτ (piPairing_isAlt ha) (piPairing_nondegenerate hn)
      (piCover hτ ha hn D E x)).left.val : ℂ) =
        ∏ i, ((D i).coords hτ (ha i) (hn i) (x i)).left.val.val := by
  rw [coords_piCover]
  exact map_prod ((Units.coeHom ℂ).comp (rootsOfUnity 8 ℂ).subtype)
    (fun i => ((D i).coords hτ (ha i) (hn i) (x i)).left) Finset.univ

theorem piComparison_scalar (hψ : ψ ≠ 1) (L : ∀ i, Submodule k (V i))
    (g : ∀ i, isometryGroup (η i)) :
    (gammaTilde hψ (.ofAdd (graphComparison (piPairing η) (Submodule.pi Set.univ L)
      (piIsometry η g))) : ℂ) =
        ∏ i, (gammaTilde hψ (.ofAdd (graphComparison (η i) (L i) (g i))) : ℂ) := by
  rw [graphComparison_pi, ofAdd_sum]
  exact map_prod (Circle.coeHom.comp (gammaTilde hψ)) _ _

theorem piModel_weil (x : ∀ i, (D i).Cover hτ (ha i) (hn i))
    (f : ∀ i, lagrangianEquivariantSubmodule (η i) ψ (L i)) :
    piModel η ψ L (fun i => (D i).weil hτ (ha i) (hn i) (hL i) (x i) (f i)) =
      E.weil hτ (piPairing_isAlt ha) (piPairing_nondegenerate hn) (piPairing_isLagrangian hL)
        (piCover hτ ha hn D E x) (piModel η ψ L f) := by
  simp only [WeilFactor.weil_apply, piCover_scalar, proj_piCover, piComparison_scalar,
    MultilinearMap.map_smul_univ]
  rw [rotation_piModel ha hL]

/-- Pulling back the Fourier–Weil representation to the separate covers gives the external tensor. -/
def piWeilEquiv : Representation.Equiv
    (externalTensor (fun i => (D i).weil hτ (ha i) (hn i) (hL i)))
    ((E.weil hτ (piPairing_isAlt ha) (piPairing_nondegenerate hn) (piPairing_isLagrangian hL)).comp
      (piCover hτ ha hn D E)) :=
  Representation.Equiv.mk (piModelEquiv ψ ha hL) fun x => by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro f
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      MonoidHom.comp_apply, externalTensor_tprod, piModelEquiv_tprod]
    exact piModel_weil hτ ha hn D E hL x f

theorem piModel_jacobi (x : ∀ i, Jacobi ((D i).proj hτ (ha i) (hn i)))
    (f : ∀ i, lagrangianEquivariantSubmodule (η i) ψ (L i)) :
    piModel η ψ L (fun i => (D i).jacobiRep hτ (ha i) (hn i) (hL i) (x i) (f i)) =
      E.jacobiRep hτ (piPairing_isAlt ha) (piPairing_nondegenerate hn) (piPairing_isLagrangian hL)
        (piJacobi hτ ha hn D E x) (piModel η ψ L f) := by
  simp only [WeilFactor.jacobiRep_apply, piJacobi_right, piJacobi_left, piCover_scalar,
    proj_piCover, piComparison_scalar, MultilinearMap.map_smul_univ]
  rw [rotation_piModel ha hL, heis_piModel ha]

/-- The external tensor product formula on the full semidirect products. -/
def piJacobiEquiv : Representation.Equiv
    (externalTensor (fun i => (D i).jacobiRep hτ (ha i) (hn i) (hL i)))
    ((E.jacobiRep hτ (piPairing_isAlt ha) (piPairing_nondegenerate hn)
      (piPairing_isLagrangian hL)).comp (piJacobi hτ ha hn D E)) :=
  Representation.Equiv.mk (piModelEquiv ψ ha hL) fun x => by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro f
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      MonoidHom.comp_apply, externalTensor_tprod, piModelEquiv_tprod]
    exact piModel_jacobi hτ ha hn D E hL x f

end Langlands.Theta.FourierWeil
