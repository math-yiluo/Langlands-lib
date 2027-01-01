import Langlands.LinearAlgebra.Witt.MaslovOrbit
import Langlands.Theta.Heisenberg.Basic

/-! # Finite orthogonal sums and the symplectic and Heisenberg maps -/

noncomputable section

namespace Langlands.Witt

open Langlands.HeisenbergGroup
open Langlands.LinearMap.BilinForm (isometryGroup)

universe u

variable {ι : Type} {k : Type u} [Field k] {V : ι → Type u}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  (η : ∀ i, LinearMap.BilinForm k (V i)) (L : ∀ i, Submodule k (V i))

/-- Decompose the full product submodule into its components. -/
def piSubspaceEquiv : Submodule.pi Set.univ L ≃ₗ[k] ∀ i, L i where
  toFun x i := ⟨x.val i, x.property i (Set.mem_univ i)⟩
  invFun x := ⟨fun i => (x i).val, fun i _ => (x i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype ι]

/-- The orthogonal sum on a finite family of spaces. -/
def piPairing : LinearMap.BilinForm k (∀ i, V i) :=
  ∑ i, (η i).compl₁₂ (LinearMap.proj i) (LinearMap.proj i)

@[simp] theorem piPairing_apply (x y : ∀ i, V i) :
    piPairing η x y = ∑ i, η i (x i) (y i) := by
  simp only [piPairing, LinearMap.sum_apply]
  rfl

@[simp] theorem piPairing_single_left [DecidableEq ι] (i : ι) (x : V i) (y : ∀ i, V i) :
    piPairing η (Pi.single i x) y = η i x (y i) := by
  rw [piPairing_apply, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

@[simp] theorem piPairing_single_right [DecidableEq ι] (i : ι) (x : ∀ i, V i) (y : V i) :
    piPairing η x (Pi.single i y) = η i (x i) y := by
  rw [piPairing_apply, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

variable {η L}

theorem piPairing_isAlt (ha : ∀ i, (η i).IsAlt) : (piPairing η).IsAlt := by
  intro x
  rw [piPairing_apply]
  exact Finset.sum_eq_zero fun i _ => ha i (x i)

theorem piPairing_nondegenerate (hn : ∀ i, (η i).Nondegenerate) : (piPairing η).Nondegenerate := by
  classical
  constructor
  · intro x hx
    funext i
    exact (hn i).1 (x i) fun y => (piPairing_single_right η i x y).symm.trans (hx _)
  · intro y hy
    funext i
    exact (hn i).2 (y i) fun x => (piPairing_single_left η i x y).symm.trans (hy _)

theorem piPairing_orthogonal (η : ∀ i, LinearMap.BilinForm k (V i)) (L : ∀ i, Submodule k (V i)) :
    (Submodule.pi Set.univ L).orthogonalBilin (piPairing η) =
      Submodule.pi Set.univ (fun i => (L i).orthogonalBilin (η i)) := by
  classical
  apply le_antisymm
  · intro y hy i _ x hx
    have hm : Pi.single i x ∈ Submodule.pi Set.univ L := by
      intro j _
      by_cases h : j = i
      · subst j
        simpa using hx
      · simp [Pi.single_eq_of_ne h]
    exact (piPairing_single_left η i x y).symm.trans (hy _ hm)
  · intro y hy x hx
    change piPairing η x y = 0
    rw [piPairing_apply]
    exact Finset.sum_eq_zero fun i _ => hy i (Set.mem_univ i) _ (hx i (Set.mem_univ i))

theorem piPairing_isLagrangian (hL : ∀ i, IsLagrangian (η i) (L i)) :
    IsLagrangian (piPairing η) (Submodule.pi Set.univ L) := by
  unfold IsLagrangian at *
  rw [piPairing_orthogonal, show (fun i => (L i).orthogonalBilin (η i)) = L from funext hL]

variable (η)

/-- Block diagonal inclusion of the isometry groups. -/
def piIsometry : (∀ i, isometryGroup (η i)) →* isometryGroup (piPairing η) where
  toFun g := ⟨LinearEquiv.piCongrRight fun i => (g i).val, fun x y => by
    rw [piPairing_apply, piPairing_apply]
    exact Finset.sum_congr rfl fun i _ => (g i).property _ _⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem piIsometry_apply (g : ∀ i, isometryGroup (η i)) (x : ∀ i, V i) (i : ι) :
    (piIsometry η g).val x i = (g i).val (x i) := rfl

theorem piIsometry_injective : Function.Injective (piIsometry η) := by
  classical
  intro g h e
  funext i
  apply Subtype.ext
  ext x
  have he := congrArg (fun f : isometryGroup (piPairing η) => f.val (Pi.single i x) i) e
  simpa only [piIsometry_apply, Pi.single_eq_same] using he

theorem pi_translate (g : ∀ i, isometryGroup (η i)) (L : ∀ i, Submodule k (V i)) :
    translate (piIsometry η g) (Submodule.pi Set.univ L) =
      Submodule.pi Set.univ (fun i => translate (g i) (L i)) := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩ i hi
    exact ⟨x i, hx i hi, rfl⟩
  · intro y hy
    refine ⟨fun i => (g i).val.symm (y i), ?_, funext fun i => (g i).val.apply_symm_apply _⟩
    intro i hi
    obtain ⟨x, hx, ex⟩ := hy i hi
    change (g i).val x = y i at ex
    change (g i).val.symm (y i) ∈ L i
    rw [← ex, LinearEquiv.symm_apply_apply]
    exact hx

variable [Invertible (2 : k)]

/-- The product of Heisenberg groups maps to that of the sum by adding central coordinates. -/
def piHeisenberg : (∀ i, HeisenbergGroup (η i)) →* HeisenbergGroup (piPairing η) where
  toFun x := ⟨fun i => (x i).vec, ∑ i, (x i).cen⟩
  map_one' := by ext <;> simp
  map_mul' x y := by
    refine HeisenbergGroup.ext rfl ?_
    simp only [mul_cen, Pi.mul_apply, Finset.sum_add_distrib, piPairing_apply, Finset.mul_sum]

theorem piHeisenberg_surjective [Nonempty ι] : Function.Surjective (piHeisenberg η) := by
  classical
  intro x
  let j := Classical.arbitrary ι
  refine ⟨fun i => ⟨x.vec i, if i = j then x.cen else 0⟩, HeisenbergGroup.ext rfl ?_⟩
  change (∑ i, if i = j then x.cen else 0) = x.cen
  simp

theorem piHeisenberg_action (g : ∀ i, isometryGroup (η i)) (x : ∀ i, HeisenbergGroup (η i)) :
    piHeisenberg η (fun i => isometryAction (η i) (g i) (x i)) =
      isometryAction (piPairing η) (piIsometry η g) (piHeisenberg η x) := rfl

end Langlands.Witt
