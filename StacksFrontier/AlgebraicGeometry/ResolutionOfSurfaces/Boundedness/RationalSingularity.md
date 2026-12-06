# Rational singularities via modification cohomology

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Boundedness.RationalSingularity`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.DefinesRationalSingularity A` is defined for any domain `A`. For every normal scheme `X` and every modification `X ⟶ Spec A`, it asks for `H¹(X, 𝒪_X) = 0`, expressed as `Subsingleton` of Mathlib's sheaf cohomology `Sheaf.H` of the underlying sheaf of abelian groups of the structure sheaf. The definition does not require `A` to be local, normal, Nagata, or two-dimensional, and it requires vanishing on every normal modification, not just one.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0B4N](https://stacks.math.columbia.edu/tag/0B4N) | `DefinesRationalSingularity` | defines_rational_singularity |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Boundedness/RationalSingularity.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
