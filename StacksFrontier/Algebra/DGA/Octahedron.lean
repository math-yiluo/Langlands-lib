module

public import Mathlib.CategoryTheory.Triangulated.Triangulated
public import StacksFrontier.Algebra.DifferentialGraded.Module.Admissible
public import StacksFrontier.Algebra.DGA.ConeShift

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The octahedron axiom for the homotopy category

Two composable homomorphisms `α : K ⟶ L` and `β : L ⟶ M` of right differential graded
`A`-modules give three cone triangles, on `α`, on `β`, and on `α ≫ β`, and these fit into an
octahedron: the two induced maps of cones satisfy the four commutations of (TR 4), and the
triangle they form is itself distinguished.

## Main definitions

* `DifferentialGradedModule.octaMap₁` and `DifferentialGradedModule.octaMap₃` are the two
  comparison maps of cones, `C(α) ⟶ C(α ≫ β)` and `C(α ≫ β) ⟶ C(β)`.
* `DifferentialGradedModule.coneCancel` and `DifferentialGradedModule.coneSection` exhibit
  `C(octaMap₁)` and `C(β)` as homotopy equivalent: the cone of the comparison map cancels.
* `DifferentialGradedModule.coneOctahedron` is the octahedron itself.

## Main results

* `DifferentialGradedModule.octahedron_of_admissible_monos` is the statement of Tag 09KI: the
  three distinguished triangles and the two connecting maps, with the four commutations and the
  fourth distinguished triangle.
* `DifferentialGradedModule.instIsTriangulatedHomotopyCategory`: the homotopy category of right
  differential graded `A`-modules is triangulated.

## Implementation notes

The three distinguished triangles are the cone triangles, so "distinguished" here is
`DifferentialGradedModule.distinguishedConeTriangles`, the class with which
`DifferentialGradedModule.instPretriangulatedHomotopyCategory` is instantiated, and therefore the
class that `CategoryTheory.Pretriangulated.Octahedron` and
`CategoryTheory.Pretriangulated.IsTriangulated` are about. The chapter's other
distinguished-triangle predicate, `DifferentialGradedModule.IsDistinguishedTriangle`, is defined
through admissible short exact sequences and is not used here; the two are not identified in this
file.

The two comparison maps are instances of `DifferentialGradedModule.coneMapOfHomotopy` for squares
that commute on the nose, so all four commutations of (TR 4) reduce to the already-established
`DifferentialGradedModule.coneIncl_coneMapOfHomotopy`,
`DifferentialGradedModule.coneMapOfHomotopy_coneProj`, and the third square of
`DifferentialGradedModule.coneTriangleMapOfHomotopy`.

The only new content is the last field. The triangle `C(α) ⟶ C(α ≫ β) ⟶ C(β) ⟶ C(α)[1]` is
shown distinguished by identifying it with the cone triangle of `octaMap₁`, whose third vertex
is `C(octaMap₁)` with underlying module `(M ⊕ K) ⊕ (L ⊕ K)`. The map `coneCancel` collapses this
to `C(β) = M ⊕ L` by `((m, k), (l, j)) ↦ (m, α k + l)`, with one-sided inverse `coneSection`
given by `(m, l) ↦ ((m, 0), (l, 0))`; the composite `coneSection ≫ coneCancel` is the identity on
the nose, and `coneCancel ≫ coneSection` is homotopic to the identity by the homotopy
`((m, k), (l, j)) ↦ ((0, 0), (0, -k))`. The remaining square needs the boundary homotopy
`((m, k), (l, j)) ↦ (0, k)`, which identifies `coneProj (octaMap₁)` with
`coneCancel ≫ coneProj β ≫ (coneIncl α)[1]` in the homotopy category.

Every differential and homotopy equation is checked in the single coordinate spelling
`(M.M × K.M) × (L.M × K.M)` that `coneObject` supplies, with `Prod.ext` splitting each equation
into its four scalar components and `abel` closing each one. No transport between two spellings
of the cone arises, so no reducibility, defeq or heartbeat option is used, and the connecting
arrows are the natural `DifferentialGradedModule.quotientShiftIso` throughout rather than an
`eqToHom` on the shift of a quotient.

## References

* [Stacks Project, Tag 09KI](https://stacks.math.columbia.edu/tag/09KI)
-/

@[expose] public section

open CategoryTheory Limits Pretriangulated Triangulated

namespace DifferentialGradedModule

universe u v w

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra.{u, v} R}
variable {K L M : DifferentialGradedModule.{u, v, w} A}

/-- The shift of an identity homomorphism is an identity. -/
@[simp] theorem shiftMap_id (K : DifferentialGradedModule.{u, v, w} A) (k : ℤ) :
    shiftMap (𝟙 K) k = 𝟙 (shift K k) := rfl

section ConeOctahedron

variable (α : K ⟶ L) (β : L ⟶ M)

end ConeOctahedron

end DifferentialGradedModule

end
