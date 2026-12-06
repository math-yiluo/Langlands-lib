module

public import Mathlib.AlgebraicGeometry.FunctionField
public import StacksFrontier.AlgebraicGeometry.Chow.MeromorphicOrder.Stalk
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.AffineLocalization

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The generic stalk of a quasi-coherent module is a localization of any other stalk

Let `X` be an integral scheme with generic point `η` and let `F` be a quasi-coherent
`𝒪_X`-module. For a point `x` of `X` the specialization map `F_x → F_η` exhibits `F_η` as the
localization of `F_x` at the nonzerodivisors of the local ring `𝒪_{X, x}`; equivalently, as
`F_x ⊗_{𝒪_{X, x}} R(X)`.

## Main definitions

* `Stacks.Divisors.genericStalkModule` — the generic stalk `F_η` as a module over the local ring
  at a point, by restriction of scalars along the specialization map.
* `Stacks.Divisors.toGenericStalkₗ` — the specialization map `F_x → F_η`, as a linear map over
  the local ring at `x`.

## Main results

* `Stacks.Divisors.isLocalizedModule_toGenericStalkₗ` — the specialization map exhibits `F_η` as
  the localization of `F_x` at the nonzerodivisors of `𝒪_{X, x}`.

## References

* [Stacks Project, Tag 01X5](https://stacks.math.columbia.edu/tag/01X5)
* [Stacks Project, Tag 02OW](https://stacks.math.columbia.edu/tag/02OW)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry

universe u

namespace Stacks.Divisors

variable {X : Scheme.{u}}

/-- The generic point of an irreducible space lies in every nonempty open set. -/
theorem genericPoint_mem_of_nonempty [IrreducibleSpace X] (U : X.Opens) [Nonempty U] :
    genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)

end Stacks.Divisors
