# Syntomicity at a point and everywhere

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Syntomic.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A scheme morphism is syntomic at a point (`AlgebraicGeometry.SyntomicAt`) if it has compatible affine neighborhoods of that point and its image with a syntomic algebra map on sections; `syntomicAt_iff` restates this. A morphism is syntomic (`Syntomic`) if this condition holds at every point of the source. These definitions do not require the whole source or target to be affine. The module docstring also announces standard syntomic morphisms and local complete intersections over a field; the file does not hold them.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01UC](https://stacks.math.columbia.edu/tag/01UC) | `SyntomicAt` | syntomic_at_point |
| [01UC](https://stacks.math.columbia.edu/tag/01UC) | `Syntomic` | syntomic_morphism |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Syntomic/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 3 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.IsLocalCompleteIntersectionOverField`, `AlgebraicGeometry.IsStandardSyntomic`, `AlgebraicGeometry.isStandardSyntomic_iff_exists_arrowIso_spec`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
