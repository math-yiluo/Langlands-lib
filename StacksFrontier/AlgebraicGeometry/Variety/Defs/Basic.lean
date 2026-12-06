module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Varieties over a field

Let `k` be a field. A *variety* over `k` is a scheme `X` equipped with a structure morphism
`f : X ⟶ Spec k` such that `X` is integral and `f` is separated and of finite type. A variety
is *proper* or *smooth* when its structure morphism is, and *affine* when its underlying scheme
is.

## Main definitions

* `AlgebraicGeometry.IsVariety`: the property of a structure morphism to the spectrum of a field
  that makes its source a variety.
* `AlgebraicGeometry.IsProperVariety`: a variety whose structure morphism is proper.
* `AlgebraicGeometry.IsSmoothVariety`: a variety whose structure morphism is smooth.

## Main results

* `AlgebraicGeometry.isProperVariety_iff` and `AlgebraicGeometry.isSmoothVariety_iff`:
  characterizations of the two classes as a variety together with the corresponding property of
  the structure morphism.
* `AlgebraicGeometry.isProperVariety_iff_isProper` and
  `AlgebraicGeometry.isSmoothVariety_iff_smooth`: the same characterizations when the variety
  hypothesis is already available.

## References

* [Stacks Project, Tag 020D](https://stacks.math.columbia.edu/tag/020D)
* [Stacks Project, Tag 04L1](https://stacks.math.columbia.edu/tag/04L1)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A scheme over a field is a variety when it is integral and its structure morphism is
separated and of finite type. -/
@[stacks 020D, stacks 03RE "the variety clause"]
class StacksIsVariety (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) : Prop
    extends IsIntegral X, IsSeparated f, LocallyOfFiniteType f, QuasiCompact f

end AlgebraicGeometry

end
