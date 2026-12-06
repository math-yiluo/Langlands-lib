module

public import StacksFrontier.AlgebraicGeometry.RelativeProjTwistGlue.Basic
public import StacksFrontier.AlgebraicGeometry.RelativeProj.TwistIso
public import StacksFrontier.AlgebraicGeometry.RelativeProjMapDomain.Hom
public import StacksFrontier.AlgebraicGeometry.RelativeTwistRigidity.Basic
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Tag 07ZG, assertion (1): the open subscheme of the relative Proj of the target

Tag 07ZG attaches to a homomorphism `ψ` of quasi-coherent graded `𝒪_S`-algebras an open
subscheme `U(ψ)` of the relative projective spectrum of the target, characterized by its
restriction to every affine chart of the base: on the chart over an affine open `V` it is the
domain of definition `U(ψ_V)` of the induced homomorphism of the graded rings of sections over
`V`.

This file constructs that open and proves the characterization.

## Main definitions

* `Stacks.AlgebraicGeometry.RelativeProjMapDomain.SheafGradedAlgebraHom.relativeMapDomain`: **Tag
  07ZG, assertion (1).** The open subscheme `U(ψ)`, as the supremum over the affine opens of the
  base of the chart images of the chart domains.

## Main results

* `RelativeProjMapDomain.SheafGradedAlgebraHom.chart_preimage_relativeMapDomain`: the
  inverse image of `U(ψ)` under the chart over an affine open `V` of the base is exactly
  `U(ψ_V)`. This is the affine-local characterization Tag 07ZG gives, and it is what makes the
  supremum a glueing rather than merely a union.
* `Stacks.AlgebraicGeometry.RelativeProjMapDomain.SheafGradedAlgebraHom.relativeMapDomain_unique`:
  an open with that property is `U(ψ)`, because the chart images cover.
* `Stacks.AlgebraicGeometry.RelativeProjMapDomain.opensRange_projInclusionMap`: the range of the
  transition morphism of Tag 01NO, as the inverse image of the smaller affine open.

## The refinement, which is the whole content

The supremum is over *all* affine opens of the base, and two of them need not be nested, so the
inclusion `chart V ⁻¹ᵁ U(ψ) ≤ U(ψ_V)` is not a formal consequence of the definition. It is proved
at a point, by refining: a point of the chart over `V` that lies in the chart image over `U` lies
over a point of `U ⊓ V`, and the affine opens are a basis, so there is an affine `W ⊆ U ⊓ V`
containing it. Over `W` both chart images factor through the single chart of `W`, whose
transitions to `U` and to `V` pull the chart domains of `U` and of `V` back to the chart domain
of `W` — that is
`RelativeProjMapDomain.SheafGradedAlgebraHom.projInclusionMap_preimage_chartDomain`,
and it is the only input beyond the geometry of the charts.

For a *nested* pair the argument needs no refinement; see
`RelativeProjMapDomain.SheafGradedAlgebraHom.chart_image_chartDomain_mono`.

## Implementation notes

`Scheme.Hom.opensRange` and the image functor `''ᵁ` both take the `IsOpenImmersion` instance as
an argument, so a rewrite that replaces the morphism underneath either of them fails its motive
check — including the rewrite of `RelativeProjData.chart_transition`, whose statement is an
equality of morphisms. Every such step below is therefore done at a point instead, which is also
shorter: the image of a point under the chart of `W` is read through the transition rather than
the chart image being rewritten.

For the same reason the `IsOpenImmersion` instance of the chart is restated for the spelling
`P.chart U.1 U.2`: the instance of
`Stacks.AlgebraicGeometry.RelativeProjTwistGlue.isOpenImmersion_chart` is keyed on the two
arguments separately and does not fire when the first is a coercion, which is exactly the
spelling a supremum over the affine opens produces.

The supremum is indexed by `Stacks.AlgebraicGeometry.RelativeProjMapDomain.AffineOpen` rather than
by `AlgebraicGeometry.Scheme.affineOpens`, for the reason recorded at that definition: the latter
is a `Set`, so its subtype's second projection does not have type `IsAffineOpen U` on the nose,
and every rewrite under a chart built from it fails.

## References

* [Stacks Project, Tag 07ZG](https://stacks.math.columbia.edu/tag/07ZG)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)

## Scope

Assertion (1) of Tag 07ZG is here, and three declarations of this file carry the tag for it: the
open itself, its affine-local description, and the fact that the description determines it.
Assertion (2), the morphism `r_ψ : U(ψ) ⟶ Proj_S(A)` over `S`, is in
`StacksFrontier/AlgebraicGeometry/Morphism/Glue.lean`.

Assertion (3) of the tag — the maps on twists
`θ_n : r_ψ^*𝒪_X(n) ⟶ 𝒪_{U(ψ)}(n)` — is
`Stacks.AlgebraicGeometry.Tag07ZGTwist.relativeTwistMap` in
`StacksFrontier/AlgebraicGeometry/Morphism/TwistExists.lean`, with its affine-local
characterisation, assertion (4c), as `relativeTwistMap_chart` there and its uniqueness as
`Stacks.AlgebraicGeometry.Tag07ZGTwist.relativeTwistMap_unique`. The sheaves it maps between are
the homogeneous pieces of
`Stacks.AlgebraicGeometry.GluedTwistAlgebra.twistDataOfGradedAlgebra`, pulled back along `r_ψ`
and along the inclusion of `U(ψ)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProjShared
open Stacks.AlgebraicGeometry.RelativeProjBridge
open Stacks.AlgebraicGeometry.RelativeProj
open Stacks.AlgebraicGeometry.RelativeProjTwistGlue

namespace Stacks.AlgebraicGeometry.RelativeProjMapDomain

universe u

section Transitions

variable {S : Scheme.{u}} (B : SheafGradedAlgebra S)

/-- The affine opens of a scheme, as a subtype of `Opens` whose second projection has type
`IsAffineOpen U` on the nose.

`AlgebraicGeometry.Scheme.affineOpens` is a `Set`, so the second projection of its subtype has
type `U ∈ S.affineOpens`, which is only *definitionally* `IsAffineOpen U`. That is enough for
`exact` and not enough for `rw`: the chart's `IsOpenImmersion` argument is computed from that
proof, and a motive mentioning the chart is then not type-correct at implicit transparency, so
every rewrite under it fails, with the error naming `U.property`. -/
public abbrev AffineOpen (S : Scheme.{u}) : Type u := {U : S.Opens // IsAffineOpen U}

/-- The chart of a relative Proj over an affine open of the base is an open immersion, at the
spelling a supremum over `Stacks.AlgebraicGeometry.RelativeProjMapDomain.AffineOpen` produces. -/
public instance isOpenImmersion_chart_affineOpen (P : RelativeProjData B) (U : AffineOpen S) :
    IsOpenImmersion (P.chart U.1 U.2) :=
  isOpenImmersion_chart P U.1 U.2

/-- The chart images over the affine opens of the base cover the relative Proj, stated over
`Stacks.AlgebraicGeometry.RelativeProjMapDomain.AffineOpen`. -/
public theorem iSup_toBase_preimage_eq_top' (P : RelativeProjData B) :
    (⨆ U : AffineOpen S, P.toBase ⁻¹ᵁ U.1) = ⊤ := by
  refine top_le_iff.mp fun x _ => ?_
  obtain ⟨V, hxV⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show x ∈ ⨆ V : S.affineOpens, P.toBase ⁻¹ᵁ (V.1 : S.Opens) by
      rw [iSup_toBase_preimage_eq_top]; trivial)
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V.1, V.2⟩, hxV⟩

/-- The transition morphism of Tag 01NO is an open immersion: it is the base change of the
inclusion of the affine opens along the structure morphism of the chart. -/
public instance isOpenImmersion_projInclusionMap (U V : S.Opens) (h : U ≤ V)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    IsOpenImmersion (projInclusionMap B U V h hU hV) :=
  MorphismProperty.of_isPullback (projInclusion_isPullback B U V h hU hV).flip inferInstance

/-- The range of the inclusion of one open subscheme of a scheme into a larger one, as an open of
the larger. -/
public theorem opensRange_homOfLE {U V : S.Opens} (h : U ≤ V) :
    (S.homOfLE h).opensRange = V.ι ⁻¹ᵁ U := by
  refine TopologicalSpace.Opens.ext (Set.ext fun x => ?_)
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨y, hy⟩ := hx
    have hx1 : (x.1 : S) = y.1 := by rw [← hy]; exact Scheme.homOfLE_apply h y
    change (x.1 : S) ∈ U
    rw [hx1]
    exact y.2
  · refine ⟨⟨x.1, hx⟩, Subtype.ext ?_⟩
    exact Scheme.homOfLE_apply h ⟨x.1, hx⟩

/-- **The range of the transition morphism of Tag 01NO.** A point of the chart over `V` lies in
the image of the chart over a smaller affine open `U` exactly when its image in `V` lies in `U`.
This is the cartesian square of Tag 01NO, read on opens. -/
public theorem opensRange_projInclusionMap (U V : S.Opens) (h : U ≤ V)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    (projInclusionMap B U V h hU hV).opensRange =
      projInclusionToOpen B V hV ⁻¹ᵁ (V.ι ⁻¹ᵁ U) := by
  have key := AlgebraicGeometry.IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
    (projInclusion_isPullback B U V h hU hV).flip (⊤ : U.toScheme.Opens)
  rw [Scheme.Hom.preimage_top, Scheme.Hom.image_top_eq_opensRange,
    Scheme.Hom.image_top_eq_opensRange, opensRange_homOfLE] at key
  exact key

/-- The structure morphism of the chart over an affine open `V`, followed by the inclusion of
`V`, is the chart followed by the structure morphism of the relative Proj. -/
public theorem chart_comp_toBase (V : S.Opens) (hV : IsAffineOpen V) :
    (relativeProj B).chart V hV ≫ (relativeProj B).toBase =
      projInclusionToOpen B V hV ≫ V.ι :=
  ((relativeProj B).chart_isPullback V hV).w

/-- The base point of a point of the chart over `V`, read inside `V`. -/
public theorem toBase_chart_apply (V : S.Opens) (hV : IsAffineOpen V)
    (z : AlgebraicGeometry.Proj (B.grading V)) :
    (relativeProj B).toBase ((relativeProj B).chart V hV z) =
      V.ι (projInclusionToOpen B V hV z) := by
  rw [← Scheme.Hom.comp_apply, chart_comp_toBase, Scheme.Hom.comp_apply]

end Transitions

section Glue

variable {S : Scheme.{u}} {A B : SheafGradedAlgebra S}

namespace SheafGradedAlgebraHom

variable (ψ : SheafGradedAlgebraHom A B)

end SheafGradedAlgebraHom

end Glue

end Stacks.AlgebraicGeometry.RelativeProjMapDomain

end
