# The affine criterion for local complete intersection morphisms

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.LocalCompleteIntersection.Affine`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism between affine schemes, the geometric factorization criterion for a local complete intersection is equivalent to the algebraic criterion on global sections.

`AlgebraicGeometry.isLocalCompleteIntersectionMorphism_iff_appTop` takes a map f from X to S with both schemes affine. It identifies the condition that f is Koszul at every source point with `RingHom.IsLocalCompleteIntersection` for the induced map Γ(S, ⊤) → Γ(X, ⊤). The ring-map condition uses a surjection from a polynomial ring in finitely many variables whose kernel is locally generated along its vanishing locus by a Koszul-regular sequence.

In the forward direction, the pointwise factorization gives an affine chart closed in a smooth affine chart, with a Koszul-regular defining ideal. Smooth algebras are syntomic and hence local complete intersections. The proof lifts the generators of the defining ideal and appends them to the Koszul-regular generators of the smooth algebra's presentation on principal localizations. The localization criterion assembles these charts into the assertion for global sections.

In the reverse direction, the polynomial presentation embeds X in affine space over S. The kernel condition makes the immersion Koszul-regular, and the projection from affine space is smooth, giving the required factorization at each point.

The equivalence is for affine source and target, with the algebra map taken from global sections. It is Tag 07DB. The two definitions are Tag 069F and Tag 07D0, and the proof uses Tag 063G, Tag 07D3, Tag 0669, and Tag 07D1. The closed immersion argument uses the canonical open from Tag 063J.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07DB](https://stacks.math.columbia.edu/tag/07DB) | `isLocalCompleteIntersectionMorphism_iff_appTop` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/LocalCompleteIntersection/Affine.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 18 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isKoszulRegularImmersion_specMap_of_surjective`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
