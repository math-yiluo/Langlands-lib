# Fiber products preserve a size cutoff

Module `StacksFrontier.AlgebraicGeometry.Size.Cutoff`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If X and Y both have scheme size strictly below a cardinal κ, their fiber product over any base S again has size strictly below κ (`Scheme.size_pullback_lt`, clause (1) of Tag 000R). No size bound on S is needed. The result follows from the imported bound by the maximum of the two source sizes. The module docstring announces the existence of a cutoff cardinal and the other closure clauses, which are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [000R](https://stacks.math.columbia.edu/tag/000R) | `Scheme.size_pullback_lt` | (1) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Size/Cutoff.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 1 are kept. The 21 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
