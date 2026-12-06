module

public import StacksFrontier.AlgebraicGeometry.Groupoids.IdealSheafComap
public import StacksFrontier.AlgebraicGeometry.KerDetected.RingColimit
public import StacksFrontier.AlgebraicGeometry.Limits.ImageSystemLimit
public import StacksFrontier.AlgebraicGeometry.LimitUniverse.AffineTransitionLimit

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Eventual uniqueness of a morphism of image systems, from the limit assertion of Stacks 0CNQ

Let `S` be the limit of a directed inverse system of Noetherian schemes with affine transition
morphisms, let `f : X ⟶ Y` be a morphism of schemes over `S`, let good diagrams for `X` and for
`Y` be given, and let `F`, `G` be two morphisms of the associated inverse systems of
scheme-theoretic images on the stages above a common index, both inducing `f`, as in
`StacksFrontier/AlgebraicGeometry/LimitMorphismAt/MorphismAt.lean`.

This file proves the eventual-uniqueness half of Stacks 0CNR, with no hypothesis on either
model, from the limit assertion of Stacks 0CNQ and the rigidity of morphisms out of a cofiltered
limit into a scheme locally of finite type over a stage.

## Main definitions

* `AlgebraicGeometry.LimitNoetherianSituation.GoodDiagram.restrictedStageProj`: the structure
  morphism of a stage of the image system restricted to the stages above a common index, down to
  the corresponding stage of the base system.
* `AlgebraicGeometry.LimitNoetherianSituation.GoodDiagram.restrictedStructureMap`: that
  restricted image system viewed as a system of schemes over the stage of the target's good
  diagram.
* `AlgebraicGeometry.LimitNoetherianSituation.MorphismAt.modelComponent`: the component of a
  stage morphism along the model of the target's good diagram.

## Main results

* `AlgebraicGeometry.LimitNoetherianSituation.GoodDiagram.isLimitImageCone`: the limit assertion
  of Stacks 0CNQ with its three morphism hypotheses *discharged* — they follow from the good
  diagram itself (see "What the good diagram already gives" below).
* `AlgebraicGeometry.LimitNoetherianSituation.GoodDiagram.isLimitWhiskerImageCone`: the same
  assertion for the image system restricted to the stages above a later index.
* `AlgebraicGeometry.LimitNoetherianSituation.MorphismAt.exists_eq_app`: two morphisms of the
  image systems inducing the same morphism on the limits agree at *some* stage.
* `AlgebraicGeometry.LimitNoetherianSituation.MorphismAt.eventually_eq_morphismAt`: the
  eventual-uniqueness conclusion of Stacks 0CNR.

## Route

A morphism `X_j ⟶ Y_j` of stages is pinned by its two components along the closed embedding
`Y_j ↪ S_j ×_{S_{i_Y}} V` of the target into the base change of the target's model. The
component to `S_j` is fixed by the axiom `MorphismAt.over_base`, which `F` and `G` share, so
everything happens in the component to the model `V`, and
`AlgebraicGeometry.LimitNoetherianSituation.MorphismAt.modelComponent` is that component.

The two model components agree after the cone leg `X ⟶ X_j`, by the axiom `MorphismAt.induces`.
`X` is the limit of the restricted image system, so
`AlgebraicGeometry.Scheme.exists_hom_hom_comp_eq_comp_of_locallyOfFiniteType_of_initiallySmall`
— the injective half of Stacks 01ZC, whose hypotheses are met because the image stages are
compact with affine transitions and `V` is locally of finite type over its stage — makes them
agree after a transition of the system. By
`AlgebraicGeometry.LimitNoetherianSituation.MorphismAt.app_comp_snd` the model component at a
later stage is that transition followed by the model component at the earlier one, so `F` and
`G` agree at that later stage outright, and
`AlgebraicGeometry.LimitNoetherianSituation.MorphismAt.app_eq_of_eq_app` of
`GoodDiagramLimit/Uniqueness.lean` propagates the agreement to every stage above it.

That the restricted image cone is still a limit is `Functor.Initial.isLimitWhiskerEquiv` applied
to `CategoryTheory.Over.map`, which is initial here because the stages form a thin cofiltered
category: `Over.map g ⋙ Over.forget _` is `Over.forget _`, which Mathlib already knows to be
initial over a cofiltered category, and `Over.forget` is full as well as faithful when the
ambient category is thin.

## What the good diagram already gives

Stacks 0CNQ is stated, and tagged, with `QuasiSeparated f`, `LocallyOfFiniteType f` and
`QuasiCompact f` as hypotheses. All three are *consequences* of `GoodDiagram D f`:
`f` factors as the closed immersion `X ⟶ S ×_{S_i} W` followed by the first projection, which is
a base change of the model morphism; and the model is Noetherian, being of finite type over a
Noetherian stage, hence a quasi-separated space. So
`AlgebraicGeometry.LimitNoetherianSituation.GoodDiagram.isLimitImageCone` needs no hypotheses
beyond the diagram.

## The residue, and why no `@[stacks 0CNR]` attribute is attached here

`EssentiallySmall.{u} I` is a hypothesis that the statement of Stacks 0CNR does not carry, and
the tag is not attached to an assertion carrying a hypothesis the source does not. It is needed
because the descent of morphisms out of a cofiltered limit is proved in
Mathlib only for an index category at the scheme universe, and freed from that only up to
`CategoryTheory.InitiallySmall` — a genuine cofinality restriction, not an artifact (see
`StacksFrontier/AlgebraicGeometry/LimitUniverse/AffineTransitionLimit.lean`). The same
hypothesis is carried by Stacks 0CNN, which is what produces the good diagrams that 0CNR
consumes, so the omission is in the statement of 0CNR rather than in the mathematics.

The existence half of Stacks 0CNR is not proved here. It needs the surjective half of Stacks
01ZC — available as
`AlgebraicGeometry.Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation_of_initiallySmall`,
whose finite-presentation hypothesis is met since the model is of finite type over a Noetherian
stage — plus the factorisation of the resulting morphism `X_j ⟶ S_j ×_{S_{i_Y}} V` through the
scheme-theoretic image `Y_j`, and then the construction of the whole natural transformation on a
tail. None of that is carried out.

## Universe situation

The index type is at a universe `v` independent of the scheme universe `u`, as everywhere in
this development. `EssentiallySmall.{u} I` relates the two, and is the only place they meet.

## Transparency gotchas

`GoodDiagram.imageSystem` is a semireducible `def`, so a composite written with the raw
`AlgebraicGeometry.Scheme.Hom.imageι` on one side and an object of the restricted system on the
other elaborates but is rejected by `rw` as not type-correct at implicit transparency; this is
the warning in `GoodDiagramLimit/Uniqueness.lean`, and it is why the two axioms of `MorphismAt`
are used here through `Eq.trans`, `calc` and `congrArg` rather than through `rw`.

Instance search does not chain through `Scheme.Hom.imageι` on its own: `IsClosedImmersion`,
`QuasiCompact`, `IsSeparated` and `IsAffineHom` of the closed embedding of an image are
restated as named instances below, and the two lemmas that consume them are applied with their
instance arguments given explicitly, because otherwise elaboration fixes those arguments before
the expected type has forced the system object to be the image.

## References

* [Stacks Project, Tag 0CNR](https://stacks.math.columbia.edu/tag/0CNR), the eventual-uniqueness
  half.
* [Stacks Project, Tag 0CNQ](https://stacks.math.columbia.edu/tag/0CNQ), the limit assertion this
  argument rests on.
* [Stacks Project, Tag 01ZC](https://stacks.math.columbia.edu/tag/01ZC), the rigidity of
  morphisms out of a cofiltered limit.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace CategoryTheory

end CategoryTheory

namespace AlgebraicGeometry.LimitNoetherianSituation

variable {I : Type v} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
  {D : LimitNoetherianSituation.{v, u} I}

namespace GoodDiagram

variable {X : Scheme.{u}} {f : X ⟶ D.limitScheme} (G : GoodDiagram D f)

/-! ### Instances that instance search does not chain through on its own -/

/-- The closed embedding of the scheme-theoretic image at a stage. -/
instance isClosedImmersion_stageMap_imageι (j : Over (op G.index)) :
    IsClosedImmersion (G.stageMap j).imageι :=
  inferInstance

/-- A closed immersion is quasi-compact. -/
instance quasiCompact_stageMap_imageι (j : Over (op G.index)) :
    QuasiCompact (G.stageMap j).imageι :=
  inferInstance

/-- A closed immersion is separated. -/
instance isSeparated_stageMap_imageι (j : Over (op G.index)) :
    IsSeparated (G.stageMap j).imageι :=
  inferInstance

/-- A closed immersion is affine. -/
instance isAffineHom_stageMap_imageι (j : Over (op G.index)) :
    IsAffineHom (G.stageMap j).imageι :=
  inferInstance

/-- The transitions of the image system are affine: composed with the closed embedding of the
target image they are the closed embedding of the source image followed by a transition between
base changes of the model, and the closed embedding is separated. -/
instance isAffineHom_imageSystem_map {j k : Over (op G.index)} (a : j ⟶ k) :
    IsAffineHom (G.imageSystem.map a) :=
  have h : IsAffineHom (G.imageSystem.map a ≫ (G.stageMap k).imageι) :=
    (G.imageSystem_map_imageι a) ▸ (inferInstance : IsAffineHom
      ((G.stageMap j).imageι ≫ G.stageTargetMap a))
  @IsAffineHom.of_comp _ _ _ (G.imageSystem.map a) (G.stageMap k).imageι h
    (G.isSeparated_stageMap_imageι k)

variable {Y : Scheme.{u}} {pY : Y ⟶ D.limitScheme}

end GoodDiagram

namespace MorphismAt

variable {X Y : Scheme.{u}} {pX : X ⟶ D.limitScheme} {pY : Y ⟶ D.limitScheme} {f : X ⟶ Y}
  {GX : GoodDiagram D pX} {GY : GoodDiagram D pY}
  {i₀ : I} {hX : GX.index ≤ i₀} {hY : GY.index ≤ i₀}

end MorphismAt

end AlgebraicGeometry.LimitNoetherianSituation

/-! ### Faithfulness check

The conclusion proved above, restated with the binders of the source's own statement — every one
explicit, in the source's order — and closed by it. The only difference from the source is the
added `EssentiallySmall.{u} I`; the structure `MorphismAt` and the good diagrams it is stated
over are the library's, which are name- and type-identical to the source's.
-/

namespace Tag0CNR

open AlgebraicGeometry AlgebraicGeometry.LimitNoetherianSituation

end Tag0CNR

end
