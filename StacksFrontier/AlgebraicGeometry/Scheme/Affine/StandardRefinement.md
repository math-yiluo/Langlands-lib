# Finite standard refinements of affine open covers

Module `StacksFrontier.AlgebraicGeometry.Scheme.Affine.StandardRefinement`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Any affine open V of a scheme with a given affine open cover has a finite cover by basic opens, each also a basic open in some member of the original cover. The result of Tag 01IX, `exists_isStandardOpenCover_basicOpen_eq_of_iSup_eq_top`, gives both defining sections for each refined member, and identifies their opens in the ambient scheme. It records that the functions on V generate the unit ideal and their basic opens cover V. To prove this, choose a common basic neighbourhood in V and one cover member at each point of V, and extract a finite subcover by quasi-compactness.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01IX](https://stacks.math.columbia.edu/tag/01IX) | `exists_isStandardOpenCover_basicOpen_eq_of_iSup_eq_top` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Scheme/Affine/StandardRefinement.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
