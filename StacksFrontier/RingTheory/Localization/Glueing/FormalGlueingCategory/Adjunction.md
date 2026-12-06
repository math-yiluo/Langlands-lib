# The construction data for compatible sections

Module `StacksFrontier.RingTheory.Localization.Glueing.FormalGlueingCategory.Adjunction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative R-algebra S and finite family f in R, canonical glueing attaches the scalar extension of an R-module and its localizations. Compatible sections sends a glueing datum to the R-module of tuples satisfying the comparison equations.

`ModuleGlueingConstruction` packages the category, comparison maps and their equations, canonical and compatible-sections functors, and the natural transformation from the identity to their composite. The equations specify the action on generic and local components, including the values 1⊗m and m/1 of the transformation. `moduleGlueingConstruction` fills these fields with the canonical localization comparisons and the constructions of the preceding file. All its equations hold by definition or by the computations of the canonical comparisons on generators.

The module docstring also announces that the compatible-sections functor is right adjoint to canonical glueing; that adjunction is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05EL](https://stacks.math.columbia.edu/tag/05EL) | `moduleGlueingConstruction` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Localization/Glueing/FormalGlueingCategory/Adjunction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 44 declarations of the source file 25 are kept. The 19 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
