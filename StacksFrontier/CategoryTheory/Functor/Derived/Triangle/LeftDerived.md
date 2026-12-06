# Derived values and computing objects in distinguished triangles

Module `StacksFrontier.CategoryTheory.Functor.Derived.Triangle.LeftDerived`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a shift-commuting triangulated functor F between pretriangulated categories and a saturated denominator system W compatible with the triangulation, both existence of a derived value and the property of computing the derived functor propagate from any two vertices of a distinguished triangle to the third.

- `CategoryTheory.Functor.exists_isRightDerivedValueAt_and_isLeftDerivedValueAt_and_triangle_distinguished` gives this propagation of existence for right and left derived values separately. For any choice of three right derived values it supplies a distinguished triangle on their vertices, with maps compatible with the cocone coprojections for every denominator square. It gives the corresponding triangle for left derived values, using the cone projections. The connecting map in each case satisfies the shifted compatibility using F's shift isomorphism.
- `CategoryTheory.Functor.computesRightDerived_and_computesLeftDerived_of_distTriang` gives all three implications for each of the two computing predicates. A vertex computes the right derived functor when a value exists and the canonical map F(X) ⟶ RF(X) is invertible. The left condition uses LF(X) ⟶ F(X).

The left triangle result applies the right triangle result `DerivedFunctorValues.solution_right` of the imported file `Triangle.RightDerived` to the opposite functor and opposite triangle. Saturation and compatibility with triangulation pass to the opposite denominator system, and the proof translates the opposite coprojection identities back into projection identities, including the one involving the shift. For computation, the triangle of derived values and F applied to the original triangle are both distinguished. Evaluating the compatibility squares at the identity denominators makes the canonical maps a morphism of triangles, to which two-out-of-three for isomorphisms (Tag 014A) applies.

The results are objectwise and require only pretriangulated categories. The computing theorem has an explicit `W.ContainsIdentities` instance so the identity indices can be named, and saturation already implies this property. The theorem covers all three positions of the missing vertex; Tag 05SZ states only the case where the first two vertices compute.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05SC](https://stacks.math.columbia.edu/tag/05SC) | `exists_isRightDerivedValueAt_and_isLeftDerivedValueAt_and_triangle_distinguished` |  |
| [05SZ](https://stacks.math.columbia.edu/tag/05SZ) | `computesRightDerived_and_computesLeftDerived_of_distTriang` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 XVII 1.2.2 | `exists_isRightDerivedValueAt_and_isLeftDerivedValueAt_and_triangle_distinguished` | (ii) |
| SGA | 4 XVII 1.2.2 | `computesRightDerived_and_computesLeftDerived_of_distTriang` | (i), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Functor/Derived/Triangle/LeftDerived.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
