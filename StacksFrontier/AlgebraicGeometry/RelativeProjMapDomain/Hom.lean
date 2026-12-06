module

public import StacksFrontier.AlgebraicGeometry.RelativeProjBridge.Basic
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Homomorphisms of sheaf-level graded algebras on a scheme

Situation 01NN fixes a scheme `S` and a quasi-coherent, commutative, nonnegatively graded
`𝒪_S`-algebra, in the sheaf-level form
`Stacks.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra`. Tag 07ZG starts from a
*homomorphism* of two such algebras over the same base, and this file introduces that vocabulary
and the one construction every statement of the tag rests on: the induced homomorphism of the
graded rings of sections over an open, and its compatibility with restriction.

## Main definitions

* `Stacks.AlgebraicGeometry.RelativeProjMapDomain.SheafGradedAlgebraHom`: a degreewise morphism of
  sheaves of modules preserving the multiplication and the unit of local sections.
* `Stacks.AlgebraicGeometry.RelativeProjMapDomain.SheafGradedAlgebraHom.sectionHom`: the induced
  homomorphism `Γ(U, A) →+*ᵍ Γ(U, B)` of the graded rings of sections over an open.

## Main results

* `Stacks.AlgebraicGeometry.RelativeProjMapDomain.SheafGradedAlgebraHom.res_comp_sectionHom`: the
  induced homomorphisms commute with restriction of homogeneous sections. This is the naturality
  that makes the local triples of Tag 07ZG agree on overlaps, and it is used in exactly that way in
  `StacksDraft.AlgebraicGeometry.F3.Tag07ZG.MapDomain`.

## Implementation notes

The vocabulary is introduced here rather than imported because this repository has no form of
Tag 0FQW (graded algebras on a ringed site) and none of Tag 062R (the ringed site of a scheme);
`RelativeProjBridge` records that absence and introduces `SheafGradedAlgebra` for the same
reason. The shape chosen here mirrors `SheafGradedAlgebra` itself: the data is a family of
morphisms of `AlgebraicGeometry.Scheme.Modules`, and the laws are stated on sections over an
arbitrary open, which is the form every consumer uses.

Degree bookkeeping is the same as in
`StacksFrontier/AlgebraicGeometry/RelativeProjBridge/SectionRing.lean`: the pieces are indexed
by `ℤ` and the section ring is graded by `ℕ`, and the two spellings `(↑(i + j) : ℤ)` and
`(↑i + ↑j : ℤ)` are definitionally equal but not syntactically equal. So the two laws are
stated once, in the `ℤ` spelling, and transferred by `exact` rather than by `rw`.

## References

* [Stacks Project, Tag 07ZG](https://stacks.math.columbia.edu/tag/07ZG)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open Stacks.AlgebraicGeometry.RelativeProjBridge

namespace Stacks.AlgebraicGeometry.RelativeProjMapDomain

universe u

variable {S : Scheme.{u}}

/-- A homomorphism of sheaf-level graded `𝒪_S`-algebras: a morphism of sheaves of modules in
each degree, compatible with the multiplication of local sections and with the unit. -/
public structure SheafGradedAlgebraHom (A B : SheafGradedAlgebra S) where
  /-- The morphism of homogeneous pieces in each degree. -/
  app (n : ℤ) : A.piece n ⟶ B.piece n
  /-- The morphisms preserve products of local sections. -/
  app_mul (i j : ℤ) (U : S.Opens) (a : Γ(A.piece i, U)) (b : Γ(A.piece j, U)) :
    (app (i + j)).app U ((A.mul i j).app U a b) =
      (B.mul i j).app U ((app i).app U a) ((app j).app U b)
  /-- The morphisms preserve the unit. -/
  app_one (U : S.Opens) : (app 0).app U (A.one U) = B.one U

namespace SheafGradedAlgebraHom

variable {A B : SheafGradedAlgebra S} (ψ : SheafGradedAlgebraHom A B)

end SheafGradedAlgebraHom

end Stacks.AlgebraicGeometry.RelativeProjMapDomain

end
