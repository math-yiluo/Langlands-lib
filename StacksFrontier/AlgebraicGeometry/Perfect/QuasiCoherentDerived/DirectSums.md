# The derived category with quasi-coherent cohomology

Module `StacksFrontier.AlgebraicGeometry.Perfect.QuasiCoherentDerived.DirectSums`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme `X`, `AlgebraicGeometry.QuasicoherentDerivedCategory X` is the full subcategory of the unbounded derived category of `𝒪_X`-modules on the objects whose cohomology sheaves are quasi-coherent in every degree. It is cut out by a condition on the cohomology objects, not by a condition on the terms of a chosen complex. The derived category is the standard model (`HasDerivedCategory.standard`), so the subcategory lives in `Type (u + 1)`. The module docstring also announces that this category has arbitrary direct sums, which the file does not prove.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 XVII 5.5.32 | `QuasicoherentDerivedCategory` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Perfect/QuasiCoherentDerived/DirectSums.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 1 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.complexHomology_preservesColimitsOfShape`, `AlgebraicGeometry.complexShortComplex_preservesColimitsOfShape`, `AlgebraicGeometry.hasCoproducts_quasicoherentDerivedCategory`, `AlgebraicGeometry.shortComplexHomology_preservesColimitsOfShape`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
