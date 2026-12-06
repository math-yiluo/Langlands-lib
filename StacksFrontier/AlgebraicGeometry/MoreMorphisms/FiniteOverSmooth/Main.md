# A locally finite-type morphism is étale-locally finite over a smooth scheme

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.Main`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For f : X → S locally of finite type and x with finite local fibre dimension n, `exists_finite_over_smooth_of_locallyOfFiniteType` gives an elementary étale neighbourhood N of x and a finite map N → Y over S, where Y → S is smooth of relative dimension n. The fibre of the finite map containing the distinguished point consists of that point alone, and the residue field at its image in Y is purely transcendental over the residue field of f(x). If f is locally of finite presentation, the finite map is of finite presentation.

The proof starts with the affine quasi-finite factorization and applies the elementary étale finite-neighbourhood theorem to the quasi-finite map. This is Tag 052E; it does not assert geometrically integral fibres of Y → S.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [052E](https://stacks.math.columbia.edu/tag/052E) | `exists_finite_over_smooth_of_locallyOfFiniteType` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/FiniteOverSmooth/Main.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
