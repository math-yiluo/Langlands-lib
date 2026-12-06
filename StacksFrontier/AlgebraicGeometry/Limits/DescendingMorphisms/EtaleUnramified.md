# Étale morphisms are unramified

Module `StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.EtaleUnramified`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an étale morphism f of schemes, `AlgebraicGeometry.unramified_of_etale` proves `Unramified f`, the library's own class, which asks at every source point for affine neighborhoods on which the ring map is unramified. At each source point the étale condition supplies a pair of affine neighborhoods with an étale map on rings of sections. That ring map is unramified and satisfies the same affine-local test for the scheme morphism.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03II](https://stacks.math.columbia.edu/tag/03II) | `unramified_of_etale` | etale_unramified |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/DescendingMorphisms/EtaleUnramified.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
