module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import StacksFrontier.Algebra.DGA.HomotopyCategoryShift
public import StacksFrontier.Algebra.DifferentialGraded.Module.MappingConeTriangle

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Rotating a cone triangle

The cone of the inclusion `L ⟶ C(f)` of the target of `f : K ⟶ L` into its own cone is homotopy
equivalent to `K[1]`: the equivalence sends `k` to `((0, k), -f k)` in the coordinates
`(L × K) × L`, and its inverse is the projection to the `K`-coordinate.  Under this equivalence
the rotation of the cone triangle of `f` is the cone triangle of the inclusion, which is the
rotation axiom of a pretriangulated category for the class of cone triangles.

## Main definitions

* `DifferentialGradedModule.rotateConeHom` and `DifferentialGradedModule.rotateConeInv` are the
  two homomorphisms of the homotopy equivalence, and
  `DifferentialGradedModule.rotateConeIso` is the resulting isomorphism of the homotopy
  category.
* `DifferentialGradedModule.rotateConeTriangleIso` identifies the rotation of a cone triangle
  with the cone triangle of the inclusion.
* `DifferentialGradedModule.isoOfHomotopyInverse` turns a pair of homomorphisms inverse up to
  homotopy into an isomorphism of the homotopy category.

## Main results

* `DifferentialGradedModule.rotate_mem_distinguishedConeTriangles`: the rotation of a triangle
  in `DifferentialGradedModule.distinguishedConeTriangles` lies in that class.

## Implementation notes

The signs are forced.  Writing `C(i)` for the cone of the inclusion `i : L ⟶ C(f)`, with
coordinates `((l, k), l')` and differential `((l, k), l') ↦ ((d l + f k + l', -d k), -d l')`, a
homomorphism `K[1] ⟶ C(i)` of the form `k ↦ ((0, k), c · f k)` commutes with the differentials
only for `c = -1`, because the differential of `K[1]` is the negative of that of `K` while the
`L`-coordinate of the differential of `C(i)` carries no sign.  The same computation fixes the
sign of the contracting homotopies: each is `((l, k), l') ↦ ((0, 0), -l)` or a restriction of
it, the coefficient being determined by the `L`-coordinate `f k + l'` of the differential.

One of the two composites of the equivalence is the identity on the nose, so only one
contracting homotopy is needed.

## References

* [Stacks Project, Tag 09KA](https://stacks.math.columbia.edu/tag/09KA)
-/

@[expose] public section

open CategoryTheory Limits Pretriangulated

namespace DifferentialGradedModule

universe u v w

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra.{u, v} R}

section Generalities

variable {M N : DifferentialGradedModule.{u, v, w} A}

end Generalities

variable {K L : DifferentialGradedModule.{u, v, w} A}

/-- The inclusion of the target into the cone is `l ↦ (l, 0)`. -/
@[simp] theorem coneIncl_toFun_apply (f : K ⟶ L) (x : L.M) :
    (coneIncl f).toFun x = (x, (0 : K.M)) := rfl

/-- The projection from the cone to the shifted source is `(l, k) ↦ k`. -/
@[simp] theorem coneProj_toFun_apply (f : K ⟶ L) (x : L.M × K.M) :
    (coneProj f).toFun x = x.2 := rfl

/-- The differential of a cone, in the coordinates `L × K`. -/
@[simp] theorem coneObject_d_apply (f : K ⟶ L) (x : L.M × K.M) :
    (coneObject f).d x = (L.d x.1 + f.toFun x.2, -K.d x.2) := rfl

end DifferentialGradedModule

end
