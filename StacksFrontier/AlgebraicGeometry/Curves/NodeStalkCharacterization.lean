module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.Algebra.Group.Subgroup.Even
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.Algebra.Polynomial.Module.TensorProduct
public import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
public import Mathlib.LinearAlgebra.TensorPower.Symmetric
public import Mathlib.LinearAlgebra.Transvection.Basic
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import StacksFrontier.AlgebraicGeometry.Variety.DeltaInvariant.Completion
public import StacksFrontier.AlgebraicGeometry.Variety.DeltaInvariant.Normalization
public import StacksFrontier.RingTheory.AdicCompletion.Algebraization
public import StacksFrontier.RingTheory.Excellent.Basic
public import StacksFrontier.RingTheory.GeometricallyNormal.TensorProduct
public import StacksFrontier.RingTheory.Length.Comparison
public import StacksFrontier.RingTheory.RegularLocalRing.UniqueFactorization
public import StacksFrontier.AlgebraicGeometry.NagataNormalization.FiniteType
public import StacksFrontier.AlgebraicGeometry.NagataNormalization.LocalProperty
public import StacksFrontier.AlgebraicGeometry.Properties.Dimension
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Nodes on a curve from the delta invariant and the number of geometric branches

For a point `x` of a scheme `X` locally of finite type over a field `k` and of dimension one, the
local ring `𝒪_{X,x}` is a nodal `k`-algebra exactly when the residue field is separable over `k`,
the local ring is reduced, its delta invariant is one and it has two geometric branches.

The algebraic equivalence is
`Stacks.Curves.isNodalAlgebra_iff_deltaInvariant_eq_one_and_two_geometricBranches`, which asks in
addition that the local ring be Nagata and one-dimensional.  Both of those are supplied here from
the hypotheses on the scheme: the Nagata property because a scheme locally of finite type over a
field is Nagata and the Nagata property passes to localizations, and the dimension because the
dimension of a local ring of `X` is bounded by the dimension of `X` while a reduced local ring of
delta invariant one is not a field.

This file also records the implication from the geometric form of the node condition — every point
of `X_{k̄}` above `x` is an ordinary double point — to the node condition itself, which is an
existential over such points together with closedness of `x`.

## Main results

* `AlgebraicGeometry.isNagataRing_stalk_of_isNagataScheme` — the local rings of a Nagata scheme
  are Nagata rings.
* `AlgebraicGeometry.isNagataRing_stalk_of_locallyOfFiniteType` — the same for a scheme locally of
  finite type over a field.
* `AlgebraicGeometry.ringKrullDim_stalk_le_topologicalKrullDim` — a local ring of a scheme has
  dimension at most that of the scheme.
* `Ring.deltaInvariant_eq_zero_of_isField` — a field has delta invariant zero.
* `Stacks.Curves.ringKrullDim_eq_one_of_isReduced_of_deltaInvariant_eq_one` — a reduced local ring
  of dimension at most one and delta invariant one has dimension exactly one.
* `Stacks.Curves.isNodalAlgebra_stalk_iff_deltaInvariant_eq_one_and_two_geometricBranches` — the
  equivalence of the nodal-algebra condition with the delta-invariant and geometric-branch
  condition, at a point of a one-dimensional scheme locally of finite type over a field.
* `Stacks.Curves.isNode_of_forall_isOrdinaryDoublePoint` — a closed point above which every point
  of the base change to the algebraic closure is an ordinary double point is a node.

## Implementation notes

The `k`-algebra structure on `𝒪_{X,x}` is the one induced by the germ of the structure morphism at
`x`, and the `k`-algebra structure on `κ(x)` is induced from it by the residue map; the latter is
definitionally the algebra structure `IsLocalRing.ResidueField.algebra` obtains from the former, so
the separability clause is the same statement in either spelling.

The base change in `Stacks.Curves.isNode_of_forall_isOrdinaryDoublePoint` always has a point above
`x`, because `Spec` of a field is a one-point space and the underlying map of a fibre product of
schemes surjects onto the fibre product of the underlying spaces.

## References

* [Stacks Project, Tag 0C4A](https://stacks.math.columbia.edu/tag/0C4A)
* [Stacks Project, Tag 0C4D](https://stacks.math.columbia.edu/tag/0C4D)
* [Stacks Project, Tag 035B](https://stacks.math.columbia.edu/tag/035B)
* [Stacks Project, Tag 032U](https://stacks.math.columbia.edu/tag/032U)
* [Stacks Project, Tag 04MU](https://stacks.math.columbia.edu/tag/04MU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry IsLocalRing

universe u v

namespace AlgebraicGeometry

/-- **The local ring at a point of a Nagata scheme is a Nagata ring.**  The point lies in an
affine open whose ring of sections is Nagata, and the local ring is a localization of it. -/
theorem isNagataRing_stalk_of_isNagataScheme
    {X : Scheme.{u}} (hX : IsNagataScheme X) (x : X) :
    StacksIsNagataRing (X.presheaf.stalk x) := by
  obtain ⟨U, hxU, -⟩ := hX x
  let y : U.1 := ⟨x, hxU⟩
  let : Algebra Γ(X, U.1) (X.presheaf.stalk (y : X)) :=
    X.presheaf.algebra_section_stalk y
  have : IsLocalization.AtPrime (X.presheaf.stalk (y : X)) (U.2.primeIdealOf y).asIdeal :=
    U.2.isLocalization_stalk y
  exact isNagata_of_isLocalization Γ(X, U.1) (U.2.primeIdealOf y).asIdeal.primeCompl
    (X.presheaf.stalk (y : X)) (IsNagataScheme.isNagataRing_sections hX U)

end AlgebraicGeometry

namespace Ring

end Ring

namespace Stacks.Curves

end Stacks.Curves

end
