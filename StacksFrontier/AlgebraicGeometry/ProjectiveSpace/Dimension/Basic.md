# The standard-open cover of polynomial Proj

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Dimension.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any commutative coefficient ring `R` and variable type `σ`, `iSup_basicOpen_X_eq_top` proves that the opens `D₊(Xᵢ)`, `i ∈ σ`, cover `Proj R[Xᵢ | i ∈ σ]` with its total-degree grading. The proof applies `Proj.iSup_basicOpen_eq_top'`, the covering criterion for basic opens of homogeneous elements that generate the algebra over its degree-zero part: each variable is homogeneous of degree one, and the variables generate (`adjoin_range_X_gradeZero`). The cover needs neither finiteness nor a nonempty variable type.

The module docstring announces the dimension and equidimensionality of projective space over a field; those results are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01NG](https://stacks.math.columbia.edu/tag/01NG) | `iSup_basicOpen_X_eq_top` | standard-open covering |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Dimension/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 1 are kept. The 15 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
