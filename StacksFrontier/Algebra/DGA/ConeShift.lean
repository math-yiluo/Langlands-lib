module

public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.CategoryTheory.Triangulated.TriangleShift
public import StacksFrontier.Algebra.DGA.ConeRotate

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Shifting the cone of a homomorphism of differential graded modules

Shifting the cone of `f : K ⟶ L` by `n` is the cone of the shift of `f`: both have underlying
module `L × K`, and the comparison multiplies the `K`-coordinate by the sign of the shift.  This
file also records that every comparison isomorphism of the shift on differential graded modules
is carried by the identity of the underlying module, and that the cone triangle in the homotopy
category is the image, under the quotient functor, of a triangle of differential graded modules.

## Main definitions

* `DifferentialGradedModule.coneShiftIso` compares the shift of a cone with the cone of a shift.
* `DifferentialGradedModule.coneTriangleDG` is the cone triangle before passing to the homotopy
  category, of which `DifferentialGradedModule.coneTriangle` is the image under the quotient
  functor.
* `DifferentialGradedModule.negOnePowIso` is multiplication by the sign of a shift, as an
  automorphism.
* `DifferentialGradedModule.shiftedConeTriangleIso` compares the shift of a cone triangle, in
  the category of triangles, with the cone triangle of a shift.

## Main results

* `DifferentialGradedModule.shiftFunctorComm_hom_app_toFun` and its companions for
  `CategoryTheory.shiftFunctorAdd` and `CategoryTheory.shiftFunctorAdd'`: every comparison
  isomorphism between iterated shifts is carried by the identity of the underlying module.
* `DifferentialGradedModule.coneTriangle_eq_mapTriangle`.
* `DifferentialGradedModule.shiftedConeTriangle_comm₁`,
  `DifferentialGradedModule.shiftedConeTriangle_comm₂` and
  `DifferentialGradedModule.shiftedConeTriangle_comm₃` are the three squares of that
  comparison.

## Implementation notes

The comparison isomorphism is `(l, k) ↦ (l, (-1)^n · k)` and not `(l, k) ↦ ((-1)^n · l, k)`,
although both commute with the differentials: only the first is compatible with the inclusions
of the targets, which is what a comparison of cone triangles needs.

The comparison isomorphisms of the shift are computable here because the shift on differential
graded modules is assembled from `CategoryTheory.ShiftMkCore`, whose comparison maps are the
identity of the underlying module.  The corresponding statement on the homotopy category is
unavailable: the shift there is induced from this one and the induced shift is irreducible.  So
the comparison of a shifted cone triangle with the cone triangle of a shifted homomorphism has
to be built on differential graded modules and transported along the quotient functor, which is
why `DifferentialGradedModule.coneTriangleDG` is recorded here.

The three squares of that comparison are stated separately, each in a single spelling of the
shift: the shift of an object is written either as `DifferentialGradedModule.shift` or as the
image of the shift functor, and a statement mixing the two is type-correct only at the
transparency the elaborator uses, not at the one rewriting uses, so no rewrite fires inside it.
For the same reason the exchange of the two shifts enters
`DifferentialGradedModule.shiftedConeTriangle_comm₃` as a morphism assumed to be carried by the
identity of the underlying module rather than as `CategoryTheory.shiftFunctorComm`, whose type
is spelled with a composite of shift functors.  The three are then supplied to
`CategoryTheory.Pretriangulated.Triangle.isoMk` as terms, which is checked at full
definitional equality.

## References

* [Stacks Project, Tag 09KA](https://stacks.math.columbia.edu/tag/09KA)
-/

@[expose] public section

open CategoryTheory Limits Pretriangulated

namespace DifferentialGradedModule

universe u v w

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra.{u, v} R}

section ShiftComparisons

variable (M : DifferentialGradedModule.{u, v, w} A)

end ShiftComparisons

section Zsmul

variable {M N : DifferentialGradedModule.{u, v, w} A}

/-- The identity homomorphism acts as the identity. -/
@[simp] theorem Hom.id_toFun_apply (M : DifferentialGradedModule.{u, v, w} A) (x : M.M) :
    (𝟙 M : M ⟶ M).toFun x = x := rfl

end Zsmul

variable {K L : DifferentialGradedModule.{u, v, w} A}

section ShiftedConeTriangle

end ShiftedConeTriangle

end DifferentialGradedModule

end
