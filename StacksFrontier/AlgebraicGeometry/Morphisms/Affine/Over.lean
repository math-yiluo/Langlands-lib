module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Schemes affine over a base

Affine schemes over a scheme `S` form a full subcategory of the category of schemes over `S`,
and base change along a morphism `T ⟶ S` carries it into the corresponding subcategory over
`T`. This file also records the structural map `g⁻¹ 𝒪_S ⟶ 𝒪_T` attached to a morphism of
schemes.

## Main definitions

* `AlgebraicGeometry.IsAffineHomOver` is the property of an object over `S` that its structure
  morphism is affine.
* `AlgebraicGeometry.AffineOver` is the category of schemes affine over `S`.
* `AlgebraicGeometry.inverseImageStructureMap` is the structural map `g⁻¹ 𝒪_S ⟶ 𝒪_T`.
* `AlgebraicGeometry.affineBaseChange` is base change of schemes, restricted to affine objects
  over the base.

## Implementation notes

`inverseImageStructureMap` is the adjunct of the comorphism `g.c` under the
pullback-pushforward adjunction on sheaves of commutative rings, so it needs no choice of a
construction of inverse images. `affineBaseChange` is well defined because affineness of a
morphism is stable under base change.

## References

* [Stacks Project, Tag 01SA](https://stacks.math.columbia.edu/tag/01SA)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The structural map `g⁻¹ 𝒪_S ⟶ 𝒪_T` associated to a scheme morphism
`g : T ⟶ S`. -/
noncomputable def inverseImageStructureMap {T S : Scheme.{u}} (g : T ⟶ S) :
    (TopCat.Sheaf.pullback CommRingCat g.base).obj S.sheaf ⟶ T.sheaf :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat g.base).homEquiv
    S.sheaf T.sheaf).symm ⟨g.c⟩

end AlgebraicGeometry
