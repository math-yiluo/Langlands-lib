import Langlands.Cohomology.Tate.RestrictedProductNorms
import Langlands.ClassFieldTheory.Global.IdeleSemilocal

/-! # Tensoring restricted products and the Shapiro map with a lattice -/

noncomputable section
universe u v

open CategoryTheory
open scoped MonoidalCategory TensorProduct

namespace Langlands

open Tate.RestrictedNorms

set_option backward.isDefEq.respectTransparency false

variable {k G : Type u} [CommRing k] [Group G]

/-- A finite free tensor factor preserves the restricted product description. -/
theorem Cohomology.IsRestrictedProduct.tensorRight {ι : Type v}
    {A : Rep.{u} k G} {P U : ι → Rep.{u} k G}
    {π : ∀ i, A ⟶ P i} {j : ∀ i, U i ⟶ P i} (h : Cohomology.IsRestrictedProduct π j)
    (X : Rep.{u} k G) [Module.Free k X] [Module.Finite k X] :
    Cohomology.IsRestrictedProduct (fun i => π i ⊗ₘ 𝟙 X) (fun i => j i ⊗ₘ 𝟙 X) where
  injective i := tensor_map_injective (X := X) (j i).hom.toLinearMap (h.injective i)
  eq_zero a ha := tensor_eq_zero_of_components (fun i => (π i).hom.toLinearMap) h.eq_zero a ha
  finite a := by
    classical
    refine (Set.finite_iUnion fun m : Idx k X => h.finite (expand k X A a m)).subset ?_
    intro i hi
    by_contra e
    apply hi
    exact tensor_mem_range (π i).hom.toLinearMap (j i).hom.toLinearMap a fun m => by
      by_contra hm
      exact e (Set.mem_iUnion.mpr ⟨m, hm⟩)
  exists_eq p hp := by
    apply tensor_exists_components (X := X) (fun i => (π i).hom.toLinearMap) p
    intro m
    apply h.exists_eq
    refine hp.subset ?_
    intro i hi hmem
    obtain ⟨b, hb⟩ := hmem
    apply hi
    exact ⟨expand k X (U i) b m, by rw [← hb]; exact (expand_map (j i).hom.toLinearMap b m).symm⟩

namespace Shapiro

variable {H : Type u} [Group H] (φ : H →* G) (M : Rep.{u} k H) (X : Rep.{u} k G)

/-- Tensor a coefficient map out of a restriction with the identity. -/
abbrev tensorResMap {A : Rep.{u} k G} {B : Rep.{u} k H} (p : Rep.res φ A ⟶ B) :
    Rep.res φ (A ⊗ X) ⟶ B ⊗ Rep.res φ X := by
  change Rep.res φ A ⊗ Rep.res φ X ⟶ _
  exact p ⊗ₘ 𝟙 (Rep.res φ X)

/-- The projection formula map for coinduction, adjoint to evaluation at one. -/
def tensorCoind : Rep.coind φ M ⊗ X ⟶ Rep.coind φ (M ⊗ Rep.res φ X) :=
  Rep.resCoindToHom φ _ _ (tensorResMap φ X (coindEvalOf φ M))

private def untwist (g : G) (z : (M ⊗ Rep.res φ X : Rep k H)) : M ⊗[k] X :=
  TensorProduct.map (LinearMap.id : M →ₗ[k] M) (X.ρ g⁻¹) z

private theorem untwist_injective (g : G) : Function.Injective (untwist φ M X g) := by
  have h : Function.LeftInverse (TensorProduct.map (LinearMap.id : M →ₗ[k] M) (X.ρ g))
      (untwist φ M X g) := by
    intro z
    unfold untwist
    rw [TensorProduct.map_map, LinearMap.id_comp, ← Module.End.mul_eq_comp, ← map_mul,
      mul_inv_cancel, map_one]
    change TensorProduct.map LinearMap.id LinearMap.id (z : M ⊗[k] X) = z
    rw [TensorProduct.map_id]
    rfl
  exact h.injective

private theorem untwist_equivariant (z : Rep.coind φ (M ⊗ Rep.res φ X)) (h : H) (g : G) :
    untwist φ M X (φ h * g) (z.1 (φ h * g)) =
      TensorProduct.map (M.ρ h) LinearMap.id (untwist φ M X g (z.1 g)) := by
  rw [z.2 h g]
  change TensorProduct.map (LinearMap.id : M →ₗ[k] M) (X.ρ (φ h * g)⁻¹)
    (TensorProduct.map (M.ρ h) (X.ρ (φ h)) (z.1 g)) = _
  unfold untwist
  rw [TensorProduct.map_map, TensorProduct.map_map, LinearMap.id_comp, LinearMap.id_comp,
    LinearMap.comp_id, ← Module.End.mul_eq_comp, ← map_mul, mul_inv_rev, inv_mul_cancel_right]

private theorem untwist_tensorCoind (s : (Rep.coind φ M ⊗ X : Rep k G)) (g : G) :
    untwist φ M X g (((tensorCoind φ M X).hom s).1 g) =
      TensorProduct.map (evalAt φ M g) (LinearMap.id : X →ₗ[k] X) s :=
  (evalAt_tensor φ M X g s).symm

variable [Module.Free k X] [Module.Finite k X]

theorem tensorCoind_injective : Function.Injective (tensorCoind φ M X).hom := by
  intro s t e
  apply expand_ext
  intro m
  apply Subtype.ext
  funext g
  change evalAt φ M g (expand k X (Rep.coind φ M) s m) =
    evalAt φ M g (expand k X (Rep.coind φ M) t m)
  rw [← expand_map, ← expand_map, ← untwist_tensorCoind, ← untwist_tensorCoind, e]

theorem tensorCoind_surjective : Function.Surjective (tensorCoind φ M X).hom := by
  intro z
  have h : ∀ m : Idx k X, ∃ f : Rep.coind φ M, ∀ g,
      evalAt φ M g f = expand k X M (untwist φ M X g (z.1 g)) m := by
    intro m
    refine ⟨⟨fun g => expand k X M (untwist φ M X g (z.1 g)) m, ?_⟩, fun _ => rfl⟩
    intro h g
    exact (congrArg (fun t => expand k X M t m) (untwist_equivariant φ M X z h g)).trans
      (expand_map (M.ρ h) _ m)
  obtain ⟨s, hs⟩ := tensor_exists_components (evalAt φ M) (fun g => untwist φ M X g (z.1 g)) h
  refine ⟨s, Subtype.ext (funext fun g => untwist_injective φ M X g ?_)⟩
  rw [untwist_tensorCoind, hs]

private theorem iso_of_coind {A : Rep.{u} k G} {B : Rep.{u} k H} (p : Rep.res φ A ⟶ B)
    (hφ : Function.Injective φ) (hp : IsIso (Rep.resCoindToHom φ A B p)) (n : ℕ) :
    IsIso (groupCohomology.map φ p n) := by
  rw [← map_resCoindToHom_comp_shapiroMapOf]
  have := isIso_shapiroMapOf hφ B n
  have : IsIso (groupCohomology.map (A := A) (MonoidHom.id G) (Rep.resCoindToHom φ A B p) n) :=
    Iso.isIso_hom ((groupCohomology.functor k G n).mapIso (asIso (Rep.resCoindToHom φ A B p)))
  infer_instance

/-- Shapiro's isomorphism for a coinduced module tensored with a lattice. -/
theorem isIso_tensorShapiro (hφ : Function.Injective φ) (n : ℕ) :
    IsIso (groupCohomology.map φ (tensorResMap φ X (coindEvalOf φ M)) n) := by
  have : Mono (tensorCoind φ M X) := (Rep.mono_iff_injective _).mpr (tensorCoind_injective φ M X)
  have : Epi (tensorCoind φ M X) := (Rep.epi_iff_surjective _).mpr (tensorCoind_surjective φ M X)
  exact iso_of_coind φ _ hφ (isIso_of_mono_of_epi (tensorCoind φ M X)) n

omit [Module.Free k X] [Module.Finite k X] in
theorem map_tensor_comp {A B : Rep.{u} k G} (f : A ⟶ B) (p : Rep.res φ B ⟶ M) (n : ℕ) :
    groupCohomology.map (MonoidHom.id G) (f ⊗ₘ 𝟙 X) n ≫
        groupCohomology.map φ (tensorResMap φ X p) n =
      groupCohomology.map φ (tensorResMap φ X ((Rep.resFunctor φ).map f ≫ p)) n := by
  rw [← groupCohomology.map_comp]
  apply groupCohomology.map_congr rfl
  apply TensorProduct.ext'
  intro a x
  change TensorProduct.map p.hom.toLinearMap LinearMap.id
      (TensorProduct.map f.hom.toLinearMap LinearMap.id (a ⊗ₜ[k] x)) =
    TensorProduct.map (p.hom.toLinearMap.comp f.hom.toLinearMap) LinearMap.id (a ⊗ₜ[k] x)
  simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.id_apply]

/-- A class maps to zero in a coinduced block if its local component is zero. -/
theorem tensor_block_zero (hφ : Function.Injective φ) {A : Rep.{u} k G} (p : Rep.res φ A ⟶ M)
    (n : ℕ) (x : groupCohomology (A ⊗ X) n)
    (hx : groupCohomology.map φ (tensorResMap φ X p) n x = 0) :
    groupCohomology.map (MonoidHom.id G) (Rep.resCoindToHom φ A M p ⊗ₘ 𝟙 X) n x = 0 := by
  let s := groupCohomology.map φ (tensorResMap φ X (coindEvalOf φ M)) n
  have : IsIso s := isIso_tensorShapiro φ M X hφ n
  apply (ModuleCat.mono_iff_injective s).mp inferInstance
  have he : (Rep.resFunctor φ).map (Rep.resCoindToHom φ A M p) ≫ coindEvalOf φ M = p := by
    ext a
    change p.hom (A.ρ 1 a) = p.hom a
    rw [map_one]
    rfl
  rw [map_zero, ← ConcreteCategory.comp_apply]
  unfold s
  rw [map_tensor_comp, he]
  exact hx

end Shapiro
end Langlands
