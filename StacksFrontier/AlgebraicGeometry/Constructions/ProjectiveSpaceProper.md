# Properness of projective space over a scheme

Module `StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceProper`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The theorem `isProper_terminalFrom_projectiveSpaceAtUniverse` gives properness of the integral projective-space model over the terminal scheme. The degree-zero piece of the polynomial ring is its coefficient ring, and the polynomial algebra is of finite type, so the Proj map to the degree-zero spectrum is proper. That spectrum is terminal. The instance `projectiveSpaceOver.isProper` then gives properness of projective space over any scheme S by stability under base change. No Noetherian hypothesis on S is required. The separatedness over a separated base that the module docstring announces is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01NH](https://stacks.math.columbia.edu/tag/01NH) | `isProper` | universally closed |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/ProjectiveSpaceProper.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.projectiveSpaceOver.isSeparated`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
