# Module-valued and abelian cohomology over an open agree

Module `StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.ComparisonAndDegreeZero`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space, R a sheaf of rings on X (in one universe u), U an open of X and n ∈ ℕ. The definition `rightDerivedSectionsForgetIso R U n` is an isomorphism of functors from sheaves of R-modules to abelian groups between two ways of computing Hⁿ(U, −): the n-th right derived functor of the R(U)-module-valued sections functor `SheafOfModules.evaluation R (op U)` followed by forgetting to abelian groups, and the forgetful functor `SheafOfModules.toSheaf R` to abelian sheaves followed by the n-th right derived functor of abelian sections over U. It is by definition `canonicalSectionsForgetIso R U n` of the imported file on compatibility with restriction, and it carries Tag 01F1, part (1).

The module docstring also announces the normalization of this isomorphism in degree 0 and a formula for the comparison of Tag 03FD at the level of Ext in every degree; none of this is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01F1](https://stacks.math.columbia.edu/tag/01F1) | `rightDerivedSectionsForgetIso` | part (1) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/ModuleComparison/ComparisonAndDegreeZero.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 1 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
