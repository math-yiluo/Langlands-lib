# Admissible maps and short exact sequences of DG modules

Module `StacksFrontier.Algebra.DifferentialGraded.Module.Admissible`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a differential graded algebra over a commutative ring and work with right DG A-modules. `DifferentialGradedModule.GradedHom` is a degree-zero R-linear and right A-linear map, not required to commute with d; `Hom.toGradedHom` forgets differential compatibility.

`IsAdmissibleMono` and `IsAdmissibleEpi` require respectively a graded retraction and a graded section, without requiring them to be DG maps. The former gives injectivity by its left inverse (`IsAdmissibleMono.injective`). `IsAdmissibleShortExact` packages injectivity, surjectivity, image equal to kernel, and both graded splitting conditions. The module docstring also announces surjectivity of an admissible epimorphism; it is not proved in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09JT](https://stacks.math.columbia.edu/tag/09JT) | `IsAdmissibleMono` | part (1) |
| [09JT](https://stacks.math.columbia.edu/tag/09JT) | `IsAdmissibleEpi` | part (2) |
| [09JT](https://stacks.math.columbia.edu/tag/09JT) | `IsAdmissibleShortExact` | part (3) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/Admissible.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 17 are kept. The 1 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.IsAdmissibleEpi.surjective`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
