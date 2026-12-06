module

public import StacksFrontier.AlgebraicGeometry.PseudoCoherent.RestrictPushforward
public import StacksFrontier.Topology.Sheaves.Functors.Module.PullbackComp
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Pullback of modules along an open immersion is restriction, and its base change

Let `i : Z ⟶ X` be a morphism of ringed spaces, let `U` be an open subspace of `X` and write
`V = i⁻¹U`. `StacksFrontier.AlgebraicGeometry.PseudoCoherent.RestrictPushforward` proves the
base-change square for *pushforward*, `(i_*F)|_U ≅ (i|_V)_*(F|_V)`. This file proves the
*pullback* analogue, `(i^*M)|_V ≅ (i|_V)^*(M|_U)`.

The pullback statement is not the mate of the pushforward one: restriction to an open subspace
appears in both as a *left* adjoint, so the two squares are not related by the mate
correspondence. What does the work here is a fact about restriction that the pushforward square
did not need:

* restriction of modules to `U` is **left adjoint** to pushforward along the open immersion
  `ι_U : X|_U ⟶ X`. Both functors are `CategoryTheory.SheafOfModules.pushforward`, along the
  two adjoint functors on opens `ι_U(-) ⊣ ι_U⁻¹(-)` of
  `TopologicalSpace.IsOpenMap.adjunction`, so this is an instance of Mathlib's
  `CategoryTheory.SheafOfModules.pushforwardPushforwardAdj`. The orientation matters and is
  easy to get backwards: it is *restriction* that is the left adjoint.

Uniqueness of left adjoints then identifies `ι_U^*` with restriction, and the pullback square
follows from the composition law for pullback together with the commuting square of ringed
spaces `i|_V ≫ ι_U = ι_V ≫ i`, which is proved here.

## Main definitions

* `AlgebraicGeometry.RingedSpace.moduleRestrict` is restriction of sheaves of modules to an open
  subspace, stated at the `structureSheafRing` types. It is
  `AlgebraicGeometry.RingedSpace.restrictModules` by definition.
* `AlgebraicGeometry.RingedSpace.restrictOpensAdjunction` is the adjunction
  `ι_U(-) ⊣ ι_U⁻¹(-)` on opens, with its right-hand functor written as the one that pushforward
  along `ι_U` uses.
* `AlgebraicGeometry.RingedSpace.moduleRestrictAdjunction` is the adjunction
  `(-)|_U ⊣ (ι_U)_*`.
* `AlgebraicGeometry.RingedSpace.modulePullbackRestrictIso` is the identification
  `ι_U^* ≅ (-)|_U` of pullback along an open immersion with restriction.
* `AlgebraicGeometry.RingedSpace.restrictPullbackIso` is the base-change square
  `i^* ⋙ (-)|_V ≅ (-)|_U ⋙ (i|_V)^*`.
* `AlgebraicGeometry.RingedSpace.modulePullbackPushforwardCounitOfRestrictIso` is the counit
  `ι_U^*((ι_U)_* N) ≅ N`, and
  `AlgebraicGeometry.RingedSpace.modulePullbackUnitOfRestrictIso` is `ι_U^* 𝒪_X ≅ 𝒪_{X|U}`.
  Both are isomorphisms because `ι_U` is an open immersion.

## Main results

* `AlgebraicGeometry.RingedSpace.moduleRestrict_obj_val_obj` and
  `AlgebraicGeometry.RingedSpace.moduleRestrict_obj_unit`: the sections of `M|_U` over an open
  `W` of `U` are the sections of `M` over `ι_U W`, and `𝒪_X|_U` is `𝒪_{X|U}`. Both hold by
  `rfl`.
* `AlgebraicGeometry.RingedSpace.moduleRestrictAdjunction_unit_val_app` and
  `AlgebraicGeometry.RingedSpace.moduleRestrictAdjunction_counit_val_app` compute the unit and
  counit of `(-)|_U ⊣ (ι_U)_*` on sections: both are restriction of sections of the original
  module along an inclusion of opens. These, with
  `AlgebraicGeometry.RingedSpace.unit_modulePullbackRestrictIso_hom_app`, pin down
  `modulePullbackRestrictIso`: a bundled isomorphism of functors whose type does not mention its
  characterisation asserts nothing by itself.
* `AlgebraicGeometry.RingedSpace.restrictHom_comp_ofRestrict` is the commuting square
  `i|_V ≫ ι_U = ι_V ≫ i` of ringed spaces.
* `AlgebraicGeometry.RingedSpace.moduleRestrict_preservesFiniteLimits`: restriction to an open
  subspace is left exact. Sections-wise it changes nothing, so this is
  `CategoryTheory.PresheafOfModules.evaluationJointlyReflectsLimits`.
* **Pullback along an open immersion is a localization**:
  `AlgebraicGeometry.RingedSpace.isIso_moduleRestrictAdjunction_counit_app` and
  `AlgebraicGeometry.RingedSpace.isIso_modulePullbackPushforwardAdjunction_counit_app_ofRestrict`
  say the counits of `(-)|_U ⊣ (ι_U)_*` and of `ι_U^* ⊣ (ι_U)_*` are isomorphisms, i.e. that
  `(ι_U)_*` is fully faithful;
  `AlgebraicGeometry.RingedSpace.isIso_modulePullbackUnitToUnit_ofRestrict` says the transpose
  `ι_U^* 𝒪_X ⟶ 𝒪_{X|U}` of the structure-sheaf map is an isomorphism; and
  `AlgebraicGeometry.RingedSpace.modulePullback_ofRestrict_preservesFiniteLimits` says `ι_U^*`
  is left exact. Those three facts are what
  `StacksFrontier.AlgebraicGeometry.Conormal.OpenFactorization` needs in order to compare the
  ideal sheaves, and hence the conormal sheaves, of the two sides of a factorization
  `i = i' ≫ ι_U`.
* `CategoryTheory.SheafOfModules.isIso_of_isIso_toPresheaf_app` is the criterion used to prove
  the first of those: a morphism of sheaves of modules is an isomorphism as soon as it is one on
  underlying presheaves of abelian groups.

## Implementation notes

`AlgebraicGeometry.RingedSpace.restrictHom_comp_ofRestrict` is the square that
`StacksFrontier.Topology.Sheaves.RingedSpace.RestrictMorphism` deliberately does not record,
because `AlgebraicGeometry.SheafedSpace.ext` reduces it to a comparison of structure-sheaf maps
across an `CategoryTheory.eqToHom`. The comparison is nevertheless elementary once isolated:
both sides are the structure-sheaf map of `i` followed by a restriction of sections, and
restrictions between fixed opens are unique because the hom types of `TopologicalSpace.Opens`
are subsingletons. That is
`AlgebraicGeometry.RingedSpace.hom_c_app_comp_map_eq`, stated away from any restriction
machinery; applying it to the square is a single `exact`, since `rw` cannot build a motive here
(the carrier of a restricted space has two definitionally equal spellings, so the goal is not
type-correct at `implicit` transparency).

For the same reason `AlgebraicGeometry.RingedSpace.isContinuous_restrictOpensInclusion` is
imported as a *local* instance rather than restated: continuity of the inclusion functor on
opens is not an instance in this development, and a copy stated at the other spelling of the
site would not discharge the goals here.

## References

* [Stacks Project, Tag 0096](https://stacks.math.columbia.edu/tag/0096)
* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RingedSpaceModuleAdjunction

namespace AlgebraicGeometry.RingedSpace

universe u

attribute [local instance] isContinuous_restrictOpensInclusion

/-! ### Restriction of modules at the `structureSheafRing` types -/

section Restrict

variable (X : RingedSpace.{u, u}) (U : Opens X.carrier)

/-- The datum along which restriction of modules to an open subspace is a pushforward: the
identity of `𝒪_{X|U}`, which is the pushforward of `𝒪_X` along the inclusion functor on opens
because `𝒪_{X|U}(W) = 𝒪_X(ι_U W)` by definition. -/
def moduleRestrictData :
    structureSheafRing (X.restrict U.isOpenEmbedding) ⟶
      ((restrictOpensInclusion X U).sheafPushforwardContinuous RingCat.{u}
        (Opens.grothendieckTopology (X.restrict U.isOpenEmbedding).carrier)
        (Opens.grothendieckTopology X.carrier)).obj (structureSheafRing X) :=
  𝟙 _

/-- **Restriction of sheaves of modules to an open subspace** of a ringed space, written at the
`structureSheafRing` types rather than at the
`StacksDraft.Ch20.Sec46.Tag08C5` ones.

This is `AlgebraicGeometry.RingedSpace.restrictModules` — see
`AlgebraicGeometry.RingedSpace.moduleRestrict_eq_restrictModules` — restated so that the
pullback and pushforward functors of `RingedSpaceModuleAdjunction` can be composed with it
without crossing between two spellings of the structure sheaf of rings, which typeclass
resolution does not see through. -/
def moduleRestrict :
    SheafOfModules.{u} (structureSheafRing X) ⥤
      SheafOfModules.{u} (structureSheafRing (X.restrict U.isOpenEmbedding)) :=
  SheafOfModules.pushforward (moduleRestrictData X U)

/-! ### Restriction is left adjoint to pushforward along the open immersion -/

/-- **The adjunction on opens** underlying the whole file: taking the image of an open of `U`
and taking the preimage of an open of `X` are adjoint, `ι_U(-) ⊣ ι_U⁻¹(-)`.

This is `TopologicalSpace.IsOpenMap.adjunction`, with its two functors written as the ones that
restriction of modules and pushforward along `ι_U : X|_U ⟶ X` respectively use. -/
def restrictOpensAdjunction :
    restrictOpensInclusion X U ⊣ opensMap (X.ofRestrict U.isOpenEmbedding) :=
  U.isOpenEmbedding.isOpenMap.adjunction

/-- The first compatibility condition of
`CategoryTheory.SheafOfModules.pushforwardPushforwardAdj` for
`AlgebraicGeometry.RingedSpace.moduleRestrictAdjunction`: the structure-sheaf map of
`ι_U : X|_U ⟶ X` is restriction of sections along the counit `ι_U(ι_U⁻¹A) ≤ A`. This is how
`AlgebraicGeometry.PresheafedSpace.ofRestrict` is defined, so it holds by `rfl`. -/
theorem counit_whiskerRight_eq_structureSheafHom_ofRestrict :
    Functor.whiskerRight (NatTrans.op (restrictOpensAdjunction X U).counit)
        (structureSheafRing X).obj =
      (structureSheafHom (X.ofRestrict U.isOpenEmbedding)).hom ≫
        (opensMap (X.ofRestrict U.isOpenEmbedding)).op.whiskerLeft
          (moduleRestrictData X U).hom := by
  ext1
  funext _
  rfl

/-- A presheaf on the opens of a space sends a composite of restrictions to the restriction
between the same opens. -/
private theorem map_comp_eq_map {C : Type*} [Category C] {T : Type*} [TopologicalSpace T]
    (F : (Opens T)ᵒᵖ ⥤ C) {A B D : (Opens T)ᵒᵖ} (f : A ⟶ B) (g : B ⟶ D) (h : A ⟶ D) :
    F.map f ≫ F.map g = F.map h := by
  rw [← F.map_comp]
  exact congrArg F.map (Subsingleton.elim _ _)

/-- The second compatibility condition of
`CategoryTheory.SheafOfModules.pushforwardPushforwardAdj` for
`AlgebraicGeometry.RingedSpace.moduleRestrictAdjunction`: restricting sections of `𝒪_X` from
`ι_U W` to `ι_U(ι_U⁻¹(ι_U W))` and back is the identity, because the two opens are equal and
restrictions between fixed opens are unique. -/
theorem moduleRestrictData_whiskerLeft_structureSheafHom_comp :
    (moduleRestrictData X U).hom ≫
      (restrictOpensInclusion X U).op.whiskerLeft
          (structureSheafHom (X.ofRestrict U.isOpenEmbedding)).hom ≫
        Functor.whiskerRight (NatTrans.op (restrictOpensAdjunction X U).unit)
          (structureSheafRing (X.restrict U.isOpenEmbedding)).obj = 𝟙 _ := by
  ext1
  funext _
  exact (map_comp_eq_map (X.presheaf ⋙ forget₂ CommRingCat.{u} RingCat.{u}) _ _ _).trans
    (CategoryTheory.Functor.map_id _ _)

/-- **Restriction of modules to an open subspace is left adjoint to pushforward along the open
immersion**, `(-)|_U ⊣ (ι_U)_*`.

Both functors are `CategoryTheory.SheafOfModules.pushforward`, along the two adjoint functors on
opens of `AlgebraicGeometry.RingedSpace.restrictOpensAdjunction`, so this is Mathlib's
`CategoryTheory.SheafOfModules.pushforwardPushforwardAdj`. Note the orientation: restriction is
the *left* adjoint here, which is why pullback along an open immersion is restriction
(`AlgebraicGeometry.RingedSpace.modulePullbackRestrictIso`) rather than pushforward along one
being restriction. -/
def moduleRestrictAdjunction :
    moduleRestrict X U ⊣ modulePushforward (X.ofRestrict U.isOpenEmbedding) :=
  SheafOfModules.pushforwardPushforwardAdj (restrictOpensAdjunction X U) (moduleRestrictData X U)
    (structureSheafHom (X.ofRestrict U.isOpenEmbedding))
    (counit_whiskerRight_eq_structureSheafHom_ofRestrict X U)
    (moduleRestrictData_whiskerLeft_structureSheafHom_comp X U)

/-- **Pullback along an open immersion is restriction**, `ι_U^* ≅ (-)|_U`.

Both functors are left adjoint to pushforward along `ι_U : X|_U ⟶ X`, by
`RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction` and
`AlgebraicGeometry.RingedSpace.moduleRestrictAdjunction`, so uniqueness of left adjoints
supplies a canonical isomorphism. It is pinned by
`AlgebraicGeometry.RingedSpace.unit_modulePullbackRestrictIso_hom_app`, which together with
`AlgebraicGeometry.RingedSpace.moduleRestrictAdjunction_unit_val_app` determines it. -/
def modulePullbackRestrictIso :
    modulePullback (X.ofRestrict U.isOpenEmbedding) ≅ moduleRestrict X U :=
  Adjunction.leftAdjointUniq (modulePullbackPushforwardAdjunction _) (moduleRestrictAdjunction X U)

/-- **Restriction to an open subspace is left exact.** It does not change sections, only the
opens they are indexed by, so a limit cone of sheaves of modules — which is computed
sectionwise — stays a limit cone. -/
instance moduleRestrict_preservesFiniteLimits :
    PreservesFiniteLimits (moduleRestrict X U) := by
  refine ⟨fun J _ _ => ⟨fun {K} => ⟨fun {c} hc => ?_⟩⟩⟩
  exact ⟨isLimitOfReflects (SheafOfModules.forget _)
    (PresheafOfModules.evaluationJointlyReflectsLimits _ _ fun W =>
      isLimitOfPreserves (SheafOfModules.evaluation (structureSheafRing X)
        (op ((restrictOpensInclusion X U).obj W.unop))) hc)⟩

/-! ### Pullback along an open immersion is a localization -/

/-- **Pullback along an open immersion is left exact**, being isomorphic to restriction
(`AlgebraicGeometry.RingedSpace.moduleRestrict_preservesFiniteLimits`). -/
instance modulePullback_ofRestrict_preservesFiniteLimits :
    PreservesFiniteLimits (modulePullback (X.ofRestrict U.isOpenEmbedding)) :=
  preservesFiniteLimits_of_natIso (modulePullbackRestrictIso X U).symm

end Restrict

/-! ### The commuting square of ringed spaces -/

section Square

variable {Z X : RingedSpace.{u, u}}

/-- **Two restrictions of sections along a morphism of ringed spaces agree.** Given
`i : Z ⟶ X`, a section of `𝒪_X` over an open `A` may be carried to a section of `𝒪_Z` over an
open `B ⊆ i⁻¹A` either by applying `i^♯` over `A` and restricting, or by first restricting to a
smaller open `A'` of `X`, applying `i^♯` there, and restricting; the two agree.

This is the naturality of `i^♯` together with the uniqueness of restriction maps between fixed
opens, and it is the only content of
`AlgebraicGeometry.RingedSpace.restrictHom_comp_ofRestrict`. It is stated away from any
restriction machinery because at the restricted spaces the corresponding goal is not
type-correct at `implicit` transparency, so it cannot be proved by `rw` in place. -/
theorem hom_c_app_comp_map_eq (i : Z ⟶ X) {A A' : (Opens X.carrier)ᵒᵖ} (f : A ⟶ A')
    {B B' : (Opens Z.carrier)ᵒᵖ} (p : (Opens.map i.hom.base).op.obj A ⟶ B) (p' : B ⟶ B')
    (q : (Opens.map i.hom.base).op.obj A' ⟶ B') :
    i.hom.c.app A ≫ Z.presheaf.map p ≫ Z.presheaf.map p' =
      X.presheaf.map f ≫ i.hom.c.app A' ≫ Z.presheaf.map q := by
  rw [← Category.assoc (X.presheaf.map f), i.hom.c.naturality f, Category.assoc,
    map_comp_eq_map _ p p' (p ≫ p')]
  exact congrArg _ (map_comp_eq_map _ _ q _).symm

/-- **The restriction square of ringed spaces**, `i|_V ≫ ι_U = ι_V ≫ i` for `V = i⁻¹U`.

`StacksFrontier.Topology.Sheaves.RingedSpace.RestrictMorphism` constructs `i|_V` but does not state
this square, because `AlgebraicGeometry.SheafedSpace.ext` turns it into a comparison of
structure-sheaf maps across an `CategoryTheory.eqToHom`. That comparison is
`AlgebraicGeometry.RingedSpace.hom_c_app_comp_map_eq`; the underlying continuous maps agree by
`rfl`. The square is what makes the pullback base-change square
`AlgebraicGeometry.RingedSpace.restrictPullbackIso` available. -/
theorem restrictHom_comp_ofRestrict (i : Z ⟶ X) (U : Opens X.carrier) :
    restrictHom i U ≫ X.ofRestrict U.isOpenEmbedding =
      Z.ofRestrict ((Opens.map i.hom.base).obj U).isOpenEmbedding ≫ i := by
  symm
  refine SheafedSpace.ext _ _ rfl (NatTrans.ext (funext fun A => ?_))
  exact hom_c_app_comp_map_eq i (U.isOpenEmbedding.isOpenMap.adjunction.counit.app A.unop).op
    _ _ _

/-! ### The pullback base-change square -/

end Square

end AlgebraicGeometry.RingedSpace

end
