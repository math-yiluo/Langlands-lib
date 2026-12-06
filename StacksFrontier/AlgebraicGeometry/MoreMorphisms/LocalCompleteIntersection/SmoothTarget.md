# Cancelling a smooth target map for local complete intersections

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.LocalCompleteIntersection.SmoothTarget`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → Y and g : Y → S with g smooth. If g ∘ f is a local complete intersection, `AlgebraicGeometry.isLocalCompleteIntersectionMorphism_of_comp_of_smooth` proves that f is one. For a local factorization U ↪ P → S of g ∘ f, lift U to P ×_S Y. The projection to P is smooth, so the Koszul regularity of the composite immersion into P implies that of the lifted immersion. The projection to Y is smooth by base change, giving the required factorization; it also supplies local finite type on U, hence finite type at the point.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [069M](https://stacks.math.columbia.edu/tag/069M) | `isLocalCompleteIntersectionMorphism_of_comp_of_smooth` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/LocalCompleteIntersection/SmoothTarget.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
