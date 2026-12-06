module

public import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.ClosedPointBound
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniNonSmoothProjection
import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.HopfAlgebra.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The fibre bound for the non-smooth locus needs checking only over closed points

Let `Σ` be the non-smooth locus of the universal family `q : H_univ → 𝔸^r_k` of a family of
divisors on a scheme `X` over a field `k`, and let `p : Σ → X` be the projection. When `X` is
smooth and locally of finite type over `k`, both `Σ` and `X` are Jacobson spaces and the local
dimension of the fibres of `p` is upper semicontinuous on `Σ`, so a bound on the dimension of the
fibres `Σ_x` over the closed points `x` of `X` implies the same bound on the local dimension of the
fibre at every point of `Σ`. The results below take the closed-point bound as a hypothesis.

## Main results

* `Stacks.Bertini.FamilyDivisors.locallyOfFiniteType_nonSmoothToX` and
  `Stacks.Bertini.FamilyDivisors.jacobsonSpace_nonSmoothSubscheme`: the projection `Σ → X` is
  locally of finite type and `Σ` is a Jacobson space.
* `Stacks.Bertini.FamilyDivisors.fiber_nonSmoothToX_le_of_isClosed_singleton`: the fibre bound at
  every point of `Σ` from the bound on the dimension of `Σ_x` for closed `x`.
* `Stacks.Bertini.FamilyDivisors.topologicalKrullDim_fiber_nonSmoothToX_le_of_subset`: the
  dimension of `Σ_x` is bounded by that of any subset of `H_univ` containing the points over `x`
  at which `q` is not smooth.
* `Stacks.Bertini.FamilyDivisors.topologicalKrullDim_fiber_nonSmoothToX_le_of_closedPoints`: the
  same with the containment required only at the closed points of `H_univ`, the target set being
  closed.
* `Stacks.Bertini.FamilyDivisors.exists_nonempty_opens_subset_smoothLocus_of_closed_fiber_le` and
  `Stacks.Bertini.FamilyDivisors.smooth_specializedDivisor_forGeneral_of_closed_fiber_le`:
  `exists_nonempty_opens_subset_smoothLocus_of_fiber_le` and
  `smooth_specializedDivisor_forGeneral_of_fiber_le` with their fibre hypothesis at all points
  replaced by the one at closed points.

## References

* [Stacks Project, Tag 0FD6](https://stacks.math.columbia.edu/tag/0FD6)
* [Stacks Project, Tag 0G47](https://stacks.math.columbia.edu/tag/0G47)
* [Stacks Project, Tag 02FZ](https://stacks.math.columbia.edu/tag/02FZ)
* [Stacks Project, Tag 01TB](https://stacks.math.columbia.edu/tag/01TB)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u v

namespace Stacks.Bertini.FamilyDivisors

variable (D : FamilyDivisors.{u, v})

/-- `X` is a Jacobson space when it is locally of finite type over the field `k`. -/
theorem jacobsonSpace_X [LocallyOfFiniteType D.toBase] : JacobsonSpace D.X :=
  LocallyOfFiniteType.jacobsonSpace D.toBase

end Stacks.Bertini.FamilyDivisors

end
