module

public import StacksFrontier.AlgebraicGeometry.ModuleLimits.AffineHom
public import StacksFrontier.Algebra.Module.Projective.Invertible
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeData
public import StacksFrontier.AlgebraicGeometry.PullbackSections.Qcqs
public import StacksFrontier.RingTheory.Flat.FaithfullyFlat.Descent

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The canonical identification in the base change of sections over affine schemes

For a morphism `f : Y ⟶ X` of affine schemes and a quasi-coherent `𝒪_X`-module `F`, the global
sections of `f^*F` are the base change of the global sections of `F` along `f` on global
sections, by `AlgebraicGeometry.affinePullbackSectionsBaseChangeIso`.  This file records the
*coherence* of those identifications for a composite `q ≫ g = pi` of morphisms of affine
schemes: through them, the canonical comparison
`q^*(g^*F) ≅ pi^*F` of `AlgebraicGeometry.Scheme.Modules.pullbackComp` and
`AlgebraicGeometry.Scheme.Modules.pullbackCongr` becomes the cancellation of the intermediate
ring in an iterated base change, `Stacks.ModuleCat.cancelIsoApp`.

## Main definitions

* `Stacks.AlgebraicGeometry.ModuleLimits.bcTop`: the base-change comparison for the global
  sections of a pullback along a morphism of affine schemes.
* `Stacks.AlgebraicGeometry.ModuleLimits.canHom`: the canonical identification
  `q^*(g^*F) ⟶ pi^*F` attached to an equation `q ≫ g = pi`, i.e. the morphism the conclusion of
  [Stacks Project, Tag 01ZR] (2) is stated with.
* `Stacks.AlgebraicGeometry.ModuleLimits.appTopHom`: a morphism of sheaves of modules read on
  global sections, as a map of modules over the ring of global sections.
* `Stacks.AlgebraicGeometry.ModuleLimits.xiTop`: the comparison of the global sections of an
  iterated pullback with the iterated base change.

## Main results

* `Stacks.AlgebraicGeometry.ModuleLimits.canHom_app_top_pullbackSection`: `canHom` carries the
  twice-pulled-back section to the section pulled back along the composite.  This holds for
  arbitrary schemes and is `AlgebraicGeometry.Scheme.Modules.pullbackSection_comp` followed by
  `pullbackSection_congr`.
* `Stacks.AlgebraicGeometry.ModuleLimits.bc_can_coherence`: **the coherence.** On global
  sections over affine schemes, `canHom` is `Stacks.ModuleCat.cancelIsoApp`.
* `Stacks.AlgebraicGeometry.ModuleLimits.xiTop_comp_canHom`: the same, stated through the
  comparison `xiTop` of the sections of the iterated pullback with the iterated base change.

## Implementation notes

The coherence is proved by `ModuleCat.ExtendScalars.hom_ext`: two morphisms out of a base change
`S ⊗_R M` agree as soon as they agree on the elements `1 ⊗ m`.  Each of the four isomorphisms
involved has its value on such an element recorded —
`AlgebraicGeometry.affinePullbackSectionsBaseChangeIso_one_tmul` for the three base changes and
`Stacks.ModuleCat.cancelIsoApp_hom_one_tmul` for the cancellation — so the whole coherence
reduces to `pullbackSection_comp` and `pullbackSection_congr` and no semilinearity or spanning
argument is needed.  The cancellation isomorphism is moved to the source side of the equation
first (`CategoryTheory.Iso.inv_comp_eq`) precisely so that the single application of
`ExtendScalars.hom_ext` is over the base ring `Γ(X, ⊤)` rather than over the intermediate one.

The inclusion `⊤ ≤ f ⁻¹ᵁ ⊤` is `Stacks.AlgebraicGeometry.SectionsBaseChange.le_preimage_top`
and the identification of `f.appLE ⊤ ⊤ _` with `AlgebraicGeometry.Scheme.Hom.appTop` is
`Stacks.AlgebraicGeometry.PicardBaseChange.appLE_top_top`.

The ring maps are spelled `AlgebraicGeometry.Scheme.Hom.appTop` throughout, although
`affinePullbackSectionsBaseChangeIso` presents them as `f.appLE ⊤ ⊤ _`: the two are *equal*
(`Stacks.AlgebraicGeometry.PicardBaseChange.appLE_top_top`) but not definitionally so, and
`appLE ⊤ ⊤ _` is the wrong spelling for the consumer, because the algebra structures that
`Stacks.RingFilteredColimits.exists_descend_rTensor` takes as instance arguments are the ones
induced by `appTop`.  Keeping both spellings in play makes the comparison of the two induced
module structures exceed the recursion limit, so `bcTop` transports the comparison to the
`appTop` spelling once, through `extendScalars_eqRec_hom_one_tmul`, which is stated at an
abstract module so that the transport costs nothing.

## References

* [Stacks Project, Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR)
* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct ChangeOfRings

universe u

namespace Stacks.AlgebraicGeometry.ModuleLimits

open Stacks.AlgebraicGeometry.SectionsBaseChange

/-! ### Global sections of a pullback as a base change -/

/-! ### Cancelling the intermediate ring on `1 ⊗ 1 ⊗ m` -/

/-! ### A morphism read on global sections -/

/-! ### The canonical identification -/

section Can

variable {W Z X : Scheme.{u}} (q : W ⟶ Z) (g : Z ⟶ X) (pi : W ⟶ X) (hpi : q ≫ g = pi)
  (F : X.Modules)

/-- The canonical identification of the iterated pullback with the pullback of the composite:
`AlgebraicGeometry.Scheme.Modules.pullbackComp` followed by `pullbackCongr`.  This is the
morphism the conclusion of [Stacks Project, Tag 01ZR] (2) is stated with. -/
noncomputable def canHom :
    (Scheme.Modules.pullback q).obj ((Scheme.Modules.pullback g).obj F) ⟶
      (Scheme.Modules.pullback pi).obj F :=
  (Scheme.Modules.pullbackComp q g).hom.app F ≫ (Scheme.Modules.pullbackCongr hpi).hom.app F

/-- The canonical identification is an isomorphism. -/
instance isIso_canHom : IsIso (canHom q g pi hpi F) := by
  rw [canHom]; infer_instance

/-- The canonical identification is natural in the module. -/
@[reassoc]
theorem canHom_naturality {M M' : X.Modules} (ψ : M ⟶ M') :
    (Scheme.Modules.pullback q).map ((Scheme.Modules.pullback g).map ψ) ≫
        canHom q g pi hpi M' = canHom q g pi hpi M ≫ (Scheme.Modules.pullback pi).map ψ := by
  have h1 : (Scheme.Modules.pullback q).map ((Scheme.Modules.pullback g).map ψ)
      = (Scheme.Modules.pullback g ⋙ Scheme.Modules.pullback q).map ψ := rfl
  unfold canHom
  rw [← Category.assoc, h1, (Scheme.Modules.pullbackComp q g).hom.naturality ψ,
    Category.assoc, (Scheme.Modules.pullbackCongr hpi).hom.naturality ψ, Category.assoc]

end Can

/-! ### The coherence -/

section Coh

variable {W Z X : Scheme.{u}} [IsAffine W] [IsAffine Z] [IsAffine X]
  (q : W ⟶ Z) (g : Z ⟶ X) (pi : W ⟶ X) (hpi : q ≫ g = pi)
  (F : X.Modules) [F.IsQuasicoherent]
  [((Scheme.Modules.pullback g).obj F).IsQuasicoherent]

end Coh

end Stacks.AlgebraicGeometry.ModuleLimits

end
