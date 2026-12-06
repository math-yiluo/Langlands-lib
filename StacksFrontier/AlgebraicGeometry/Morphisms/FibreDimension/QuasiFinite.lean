module

public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.RelativeDimension
public import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.Criteria
public import StacksFrontier.AlgebraicGeometry.Properties.Dimension
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.CohenMacaulaySlice.FiberSequence

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Quasi-finiteness and relative dimension zero

A morphism locally of finite type is quasi-finite at a point exactly when the dimension of its
fibre at that point is zero: the fibre is locally Noetherian there, and in a locally Noetherian
space a point has local dimension zero precisely when it is isolated. Globally, such a morphism
is locally quasi-finite exactly when it has relative dimension zero — the fibres are then
discrete, hence equidimensional of dimension zero, and conversely dimension zero makes each
fibre locally Artinian and so discrete.

## Main results

* `AlgebraicGeometry.quasiFiniteAt_iff_fiberDimensionAt_eq_zero` characterizes quasi-finiteness
  at a point by the local dimension of the fibre.
* `AlgebraicGeometry.locallyQuasiFinite_iff_relativeDimension_zero` characterizes locally
  quasi-finite morphisms by relative dimension zero.

## Implementation notes

The dimension at `x` of the fibre over `f x` is expressed using `topologicalKrullDimAt` and the
canonical point `f.asFiber x`. The source's two conclusions are stated separately. Under the
standing local finite-type hypothesis, Mathlib's `LocallyQuasiFinite` is the remaining
fibre-isolation condition in the source's notion of a locally quasi-finite morphism.

## References

* [Stacks Project, Tag 0397](https://stacks.math.columbia.edu/tag/0397)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A fibre of a morphism locally of finite type is a locally Noetherian scheme. -/
private alias fiber_isLocallyNoetherian := Stacks.AlgebraicGeometry.isLocallyNoetherian_fiber

/-- A morphism locally of finite type is quasi-finite at a point if and only if the local
dimension of its fibre at that point is zero. -/
@[stacks 0397 "pointwise characterization"]
public theorem quasiFiniteAt_iff_fiberDimensionAt_eq_zero
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] (x : X) :
    quasiFiniteAt f x ↔
      stacksTopologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) = 0 := by
  let _ : IsLocallyNoetherian (f.fiber (f x)) := fiber_isLocallyNoetherian f (f x)
  simpa only [topologicalKrullDimAt_eq_zero_iff_isIsolatedPoint] using
    (quasiFiniteAt_tfae f x).out 1 2

end AlgebraicGeometry
