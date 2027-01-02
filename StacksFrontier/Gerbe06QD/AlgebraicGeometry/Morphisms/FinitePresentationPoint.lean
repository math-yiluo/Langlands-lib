-- Adapted for Lean 4.35.0 from AxiomMath/Stacks@d759079eeb1f37f8ae49e7c725b6b6838ac64a9e (StacksFrontier.AlgebraicGeometry.Morphisms.FinitePresentationPoint).
module

public import StacksFrontier.AlgebraicGeometry.Morphisms.FinitePresentationPoint

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import StacksCore.Tactic.StacksAttribute

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Morphisms of finite presentation

A morphism of schemes is of finite presentation at a point if, on suitable affine
neighbourhoods of that point and its image, the induced ring map is of finite
presentation. It is locally of finite presentation when this holds at every point, and it
is of finite presentation when it is additionally quasi-compact and quasi-separated.

Part (1) of Stacks 01TP is `AlgebraicGeometry.FinitePresentationAt`; affine neighbourhoods
are bundled as `Scheme.affineOpens`, and their coordinate ring map is `Scheme.Hom.appLE`.
Part (2) is Mathlib's `AlgebraicGeometry.LocallyOfFinitePresentation`, whose
`HasRingHomProperty.iff_exists_appLE` characterization identifies it with the pointwise
condition defined here. Part (3) is the conjunction of Mathlib's three constituent
morphism properties; its projection lemmas make the corresponding typeclass assumptions
available to clients.

## Main definitions

* `AlgebraicGeometry.FinitePresentationAt` expresses finite presentation at a point.
* `AlgebraicGeometry.LocallyOfFinitePresentation` (Mathlib) expresses local finite
  presentation.
* `AlgebraicGeometry.FinitePresentation` expresses finite presentation.

## Main results

* `AlgebraicGeometry.finitePresentation_isStableUnderBaseChange`: finite presentation is stable
  under base change.

## References

* [Stacks Project, Tag 01TP](https://stacks.math.columbia.edu/tag/01TP)
* [Stacks Project, Tag 01TS](https://stacks.math.columbia.edu/tag/01TS)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-  A morphism of schemes is of finite presentation at `x` if it induces a
ring map of finite presentation on some affine neighbourhood of `x` mapping
into an affine open of the target. -/
@[stacks 01TP "part (1)"]
public abbrev FinitePresentationAt {X S : Scheme.{u}} (f : X ⟶ S) (x : X) : Prop :=
  ∃ (V : S.affineOpens) (U : X.affineOpens) (_ : x ∈ U.val) (e : U.val ≤ f ⁻¹ᵁ V.val),
    (f.appLE V U e).hom.FinitePresentation


/-  The three constituent properties define a morphism of finite presentation. -/

/-  A morphism of finite presentation is locally of finite presentation. -/

/-  A morphism of finite presentation is quasi-compact. -/

/-  A morphism of finite presentation is quasi-separated. -/

/-  **Finite presentation is stable under base change.** Each of the three constituents of
`AlgebraicGeometry.FinitePresentation` is: local finite presentation by Mathlib's
`AlgebraicGeometry.locallyOfFinitePresentation_isStableUnderBaseChange`, and quasi-compactness
and quasi-separatedness by Mathlib's `MorphismProperty.IsStableUnderBaseChange` instances. -/
@[stacks 01TS "finite presentation"]
public theorem finitePresentation_isStableUnderBaseChange :
    MorphismProperty.IsStableUnderBaseChange
      (fun _ _ f => FinitePresentation f : MorphismProperty Scheme.{u}) where
  of_isPullback sq hg :=
    ⟨MorphismProperty.of_isPullback sq hg.1, MorphismProperty.of_isPullback sq hg.2.1,
      MorphismProperty.of_isPullback sq hg.2.2⟩

end AlgebraicGeometry
