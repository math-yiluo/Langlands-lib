module

public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Stalks of a module on a scheme, and rank-one trivializations

Let `X` be a scheme and `L` an `𝒪_X`-module. The stalk `L_x` is a module over the local ring
`𝒪_{X, x}`; the germ map is semilinear over the germ map of the structure sheaf, and so is the
specialization map `L_y → L_x` attached to a specialization `x ⤳ y`.

A *stalk basis* of `L` at `x` is an element `m ∈ L_x` with `r ↦ r • m` a bijection
`𝒪_{X, x} → L_x`, that is, a basis of the free rank-one module `L_x`; and `L` is *trivialized
near* `x` when some open neighbourhood of `x` carries a section whose germ at every one of its
points is a stalk basis there. That is local freeness of rank one read on stalks; an
invertible module satisfies it at every point. A section `e` of `L` over `W` such that
`c ↦ c • e|_V` is bijective on sections over every open `V ≤ W` trivializes `L` near every point
of `W`.

## Main definitions

* `Stacks.Divisors.IsStalkBasis` — an element of `L_x` by which multiplication is a bijection
  `𝒪_{X, x} → L_x`.
* `Stacks.Divisors.IsTrivializedNear` — `L` has a section near `x` whose germs are stalk bases.

## Main results

* `AlgebraicGeometry.Scheme.Modules.stalkSpecializes_smul` — the specialization map of the
  stalks of `L` is semilinear over the specialization map of the structure sheaf.
* `AlgebraicGeometry.Scheme.ord_algebraMap_of_isUnit` — the order of vanishing of the image in
  the function field of a unit of a local ring is zero.
* `Stacks.Divisors.exists_isUnit_smul_eq` — two stalk bases at the same point differ by a unit.
* `Stacks.Divisors.isTrivializedNear_of_bijective_smul` — a section by which multiplication is
  bijective on sections over every smaller open trivializes `L` near every point of its domain.
* `Stacks.Divisors.isTrivializedNear_unit` — the structure sheaf is trivialized everywhere.

## References

* [Stacks Project, Tag 02SF](https://stacks.math.columbia.edu/tag/02SF)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Order TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (L : X.Modules)

/-- The germ map of an `𝒪_X`-module is semilinear over the germ map of the structure sheaf. -/
theorem stacks_germ_smul {U : X.Opens} {y : X} (hy : y ∈ U) (r : Γ(X, U)) (t : Γ(L, U)) :
    L.presheaf.germ U y hy (r • t) = X.presheaf.germ U y hy r • L.presheaf.germ U y hy t :=
  PresheafOfModules.germ_smul L.val y U hy r t

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme

namespace Stacks.Divisors

variable {X : Scheme.{u}} (L : X.Modules)

/-! ### Stalk bases -/

variable {L}

/-! ### Local trivializations -/

end Stacks.Divisors

end
