# Smoothness and quasi-compactness of projective space

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothProjectiveVariety`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The morphism from the integral model of projective n-space to the terminal scheme is smooth (`smooth_terminalFrom_projectiveSpaceAtUniverse`), by the smoothness of polynomial Proj over its coefficient ring and the identification of the terminal scheme with the integer spectrum. It is quasi-compact (`quasiCompact_terminalFrom_projectiveSpaceAtUniverse`) by the finite standard affine cover of polynomial Proj.

The structure morphism of projective n-space over any scheme is the base change of that morphism, so the instances `projectiveSpaceOver.smooth` and `projectiveSpaceOver.quasiCompact` apply without further conditions on the base. The module docstring also announces projectivity, integrality over a domain and the variety structure over a field; these results are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0B2P](https://stacks.math.columbia.edu/tag/0B2P) | `smooth` | projective_space_smooth |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 17.3.9 | `smooth` | free E, P^n_S |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpace/SmoothProjectiveVariety.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 4 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isProjectiveMorphism_projectiveSpaceOver`, `AlgebraicGeometry.projectiveSpaceOverRing.isIntegral`, `AlgebraicGeometry.projectiveSpaceOverRing.isVariety`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
