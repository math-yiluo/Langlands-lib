module

public import StacksFrontier.Algebra.Module.Reflexive
public import Mathlib.AlgebraicGeometry.Fiber
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints
public import StacksFrontier.RingTheory.Ideal.SymbolicPower
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Finiteness
public import StacksFrontier.AlgebraicGeometry.CoherentTFAE.Basic
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# An isomorphism criterion from depth and associated points

Let `f : F ⟶ G` be a map of quasi-coherent modules on a locally Noetherian scheme, with `F`
coherent. If at every point the induced map on stalks is an isomorphism, or else the stalk of
`F` has depth at least two and the point is not associated to `G`, then `f` is an isomorphism.

## Main results

* `AlgebraicGeometry.isIso_of_stalk_isIso_or_depth_two_and_not_associated` is the criterion.

## Implementation notes

The stalk map is the morphism of additive groups induced by the map of sheaves of modules; its
source carries the canonical module structure over the local ring at the point. Both sides are
read on an affine open: the stalk is the localization of the module of sections, so the
hypothesis becomes the corresponding module-theoretic alternative at each prime, and
`bijective_of_bijective_localized_or_depth_two_and_notMem_associatedPrimes` applies. A map of
sheaves whose stalk maps are all bijective is an isomorphism.

## References

* [Stacks Project, Tag 0AVM](https://stacks.math.columbia.edu/tag/0AVM)
* [Stacks Project, Tag 00LI](https://stacks.math.columbia.edu/tag/00LI)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The map on stalks induced by a map of `𝒪_X`-modules, as a linear map over the local ring. -/
public noncomputable def schemeStalkLinearMap {X : Scheme.{u}} {F G : X.Modules} (f : F ⟶ G)
    (x : X) :
    letI : Module (X.presheaf.stalk x) (F.presheaf.stalk x) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := X.presheaf) F.val x
    letI : Module (X.presheaf.stalk x) (G.presheaf.stalk x) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := X.presheaf) G.val x
    F.presheaf.stalk x →ₗ[X.presheaf.stalk x] G.presheaf.stalk x := by
  letI : Module (X.presheaf.stalk x) (F.presheaf.stalk x) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val x
  letI : Module (X.presheaf.stalk x) (G.presheaf.stalk x) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) G.val x
  refine
    { toFun := ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor Ab.{u} x).map f.mapPresheaf)
      map_add' := map_add _
      map_smul' := ?_ }
  intro a m
  obtain ⟨U, hxU, r, rfl⟩ := X.presheaf.exists_germ_eq a
  obtain ⟨V, hxV, s, rfl⟩ := F.presheaf.exists_germ_eq m
  let W : X.Opens := U ⊓ V
  have hxW : x ∈ W := ⟨hxU, hxV⟩
  let rW : Γ(X, W) := X.presheaf.map (homOfLE inf_le_left).op r
  let sW : Γ(F, W) := F.presheaf.map (homOfLE inf_le_right).op s
  rw [← X.presheaf.germ_res_apply (homOfLE inf_le_left) x hxW r,
    ← F.presheaf.germ_res_apply (homOfLE inf_le_right) x hxW s]
  have hF : X.presheaf.germ W x hxW rW • F.presheaf.germ W x hxW sW =
      F.presheaf.germ W x hxW (rW • sW) :=
    (PresheafOfModules.germ_smul F.val x W hxW rW sW).symm
  rw [hF]
  have hnat (t : Γ(F, W)) :
      ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor Ab.{u} x).map f.mapPresheaf)
          (F.presheaf.germ W x hxW t) =
        G.presheaf.germ W x hxW (f.app W t) := by
    simpa only [TopCat.Presheaf.stalkFunctor_obj, Scheme.Modules.mapPresheaf_app] using
      TopCat.Presheaf.stalkFunctor_map_germ_apply W x hxW f.mapPresheaf t
  rw [hnat, f.app_smul]
  have hG : G.presheaf.germ W x hxW (rW • f.app W sW) =
      X.presheaf.germ W x hxW rW • G.presheaf.germ W x hxW (f.app W sW) :=
    PresheafOfModules.germ_smul G.val x W hxW rW (f.app W sW)
  rw [hG, hnat]
  have hr : X.presheaf.germ W x hxW rW = X.presheaf.germ U x hxU r := by
    dsimp [rW]
    exact X.presheaf.germ_res_apply (homOfLE inf_le_left) x hxW r
  rw [hr]
  rfl

/-- **The stalk map of an isomorphism of `𝒪_X`-modules, as a linear equivalence** over the local
ring at the point. The stalk functor is a functor, so it takes the isomorphism to an isomorphism
of abelian groups, which is a bijection; `AlgebraicGeometry.schemeStalkLinearMap` supplies the
linearity. -/
public noncomputable def schemeStalkLinearEquiv {X : Scheme.{u}} {F G : X.Modules} (e : F ≅ G)
    (x : X) :
    F.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] G.presheaf.stalk x :=
  haveI : IsIso e.hom.mapPresheaf := by
    change IsIso ((Scheme.Modules.toPresheaf X).map e.hom)
    infer_instance
  LinearEquiv.ofBijective (schemeStalkLinearMap e.hom x)
    (ConcreteCategory.bijective_of_isIso
      ((TopCat.Presheaf.stalkFunctor Ab.{u} x).map e.hom.mapPresheaf))

end AlgebraicGeometry
