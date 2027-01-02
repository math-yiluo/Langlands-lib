import Langlands.Theta.FourierWeil.PiMaslov
import Langlands.Theta.FourierWeil.FiniteCoordinates

/-! # Direct sum maps on graph extensions and their genuine pushouts -/

noncomputable section

namespace Langlands.Theta.FourierWeil

open Langlands.Witt Langlands.HeisenbergGroup WittGauss
open Langlands.LinearMap.BilinForm (isometryGroup)
open NormalizedTwoCocycle.Extension (inl)
attribute [local instance] Langlands.trivialCoefficientAction

universe u v w

variable {ι : Type} [Fintype ι] {k : Type u} [Field k] [Invertible (2 : k)] {V : ι → Type u}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  {η : ∀ i, LinearMap.BilinForm k (V i)} (hτ : MaslovIdentities.{u})
  (ha : ∀ i, (η i).IsAlt) (hn : ∀ i, (η i).Nondegenerate)

section Graph

variable [∀ i, FiniteDimensional k (V i)] {A : Type v} [CommGroup A] (χ : Multiplicative (QW k) →* A)

/-- On the graph extensions take the product of coefficients and the block diagonal isometry. -/
def piGraphMap : (∀ i, GraphExtension hτ (ha i) (hn i) χ) →*
    GraphExtension hτ (piPairing_isAlt ha) (piPairing_nondegenerate hn) χ where
  toFun x := ⟨∏ i, (x i).left, piIsometry η (fun i => (x i).right)⟩
  map_one' := by
    refine NormalizedTwoCocycle.Extension.ext ?_ rfl
    exact Finset.prod_const_one
  map_mul' x y := by
    refine NormalizedTwoCocycle.Extension.ext ?_ rfl
    rw [graph_mul_left hτ (piPairing_isAlt ha) (piPairing_nondegenerate hn) χ]
    change (∏ i, (x i * y i).left) = (∏ i, (x i).left) * (∏ i, (y i).left) *
      χ (.ofAdd (graphIndex (piPairing η) (piIsometry η fun i => (x i).right)
        (piIsometry η fun i => (y i).right)))
    simp only [graph_mul_left, graphIndex_pi, ofAdd_sum, map_prod, Finset.prod_mul_distrib]

@[simp] theorem piGraphMap_center (z : ι → A) :
    piGraphMap hτ ha hn χ (fun i => inl _ (z i)) = inl _ (∏ i, z i) := rfl

end Graph

variable [Finite k] [∀ i, Finite (V i)] {ψ : AddChar k ℂ} {hψ : ψ ≠ 1}
  (D : ι → WeilFactor.{u,v} hψ) (E : WeilFactor.{u,w} hψ)

/-- The product map on eighth-root pushouts for the orthogonal sum. -/
def piCover : (∀ i, (D i).Cover hτ (ha i) (hn i)) →*
    E.Cover hτ (piPairing_isAlt ha) (piPairing_nondegenerate hn) :=
  (E.coords hτ (piPairing_isAlt ha) (piPairing_nondegenerate hn)).symm.toMonoidHom.comp
    ((piGraphMap hτ ha hn (gammaTildeEight hψ)).comp
      (MonoidHom.pi fun i => ((D i).coords hτ (ha i) (hn i)).toMonoidHom.comp (Pi.evalMonoidHom _ i)))

@[simp] theorem coords_piCover (x : ∀ i, (D i).Cover hτ (ha i) (hn i)) :
    E.coords hτ (piPairing_isAlt ha) (piPairing_nondegenerate hn) (piCover hτ ha hn D E x) =
      piGraphMap hτ ha hn (gammaTildeEight hψ) (fun i => (D i).coords hτ (ha i) (hn i) (x i)) :=
  (E.coords hτ (piPairing_isAlt ha) (piPairing_nondegenerate hn)).apply_symm_apply _

@[simp] theorem piCover_center (z : ι → rootsOfUnity 8 ℂ) :
    piCover hτ ha hn D E (fun i => (D i).center hτ (ha i) (hn i) (z i)) =
      E.center hτ (piPairing_isAlt ha) (piPairing_nondegenerate hn) (∏ i, z i) := by
  apply (E.coords hτ (piPairing_isAlt ha) (piPairing_nondegenerate hn)).injective
  simp only [coords_piCover, WeilFactor.coords_center, piGraphMap_center]

@[simp] theorem proj_piCover (x : ∀ i, (D i).Cover hτ (ha i) (hn i)) :
    E.proj hτ (piPairing_isAlt ha) (piPairing_nondegenerate hn) (piCover hτ ha hn D E x) =
      piIsometry η (fun i => (D i).proj hτ (ha i) (hn i) (x i)) := by
  rw [← WeilFactor.coords_right, coords_piCover]
  change piIsometry η (fun i => ((D i).coords hτ (ha i) (hn i) (x i)).right) = _
  simp only [WeilFactor.coords_right]

/-- Combine `piHeisenberg` and `piCover` on the full semidirect products. -/
def piJacobi : (∀ i, Jacobi ((D i).proj hτ (ha i) (hn i))) →*
    Jacobi (E.proj hτ (piPairing_isAlt ha) (piPairing_nondegenerate hn)) where
  toFun x := ⟨piHeisenberg η (fun i => (x i).left), piCover hτ ha hn D E (fun i => (x i).right)⟩
  map_one' := SemidirectProduct.ext (map_one (piHeisenberg η)) (map_one (piCover hτ ha hn D E))
  map_mul' x y := by
    refine SemidirectProduct.ext ?_ (map_mul (piCover hτ ha hn D E)
      (fun i => (x i).right) (fun i => (y i).right))
    let g := fun i => (D i).proj hτ (ha i) (hn i) (x i).right
    let z := fun i => (y i).left
    change piHeisenberg η ((fun i => (x i).left) * (fun i => isometryAction (η i) (g i) (z i))) =
      piHeisenberg η (fun i => (x i).left) * isometryAction (piPairing η)
        (E.proj hτ (piPairing_isAlt ha) (piPairing_nondegenerate hn)
          (piCover hτ ha hn D E (fun i => (x i).right))) (piHeisenberg η z)
    rw [map_mul, proj_piCover, piHeisenberg_action]

@[simp] theorem piJacobi_left (x : ∀ i, Jacobi ((D i).proj hτ (ha i) (hn i))) :
    (piJacobi hτ ha hn D E x).left = piHeisenberg η (fun i => (x i).left) := rfl

@[simp] theorem piJacobi_right (x : ∀ i, Jacobi ((D i).proj hτ (ha i) (hn i))) :
    (piJacobi hτ ha hn D E x).right = piCover hτ ha hn D E (fun i => (x i).right) := rfl

end Langlands.Theta.FourierWeil
