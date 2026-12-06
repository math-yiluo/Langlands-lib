# The derived comparison for quasi-coherent modules

Module `StacksFrontier.AlgebraicGeometry.QuasiCoherent.WeakSerre.DerivedComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`derivedQuasicoherentComparison` is the canonical functor `D(QCoh(𝒪_X)) ⥤ D_QCoh(𝒪_X)` from the derived category of quasi-coherent modules to the full subcategory of the ambient derived category on objects with quasi-coherent cohomology. The inclusion of quasi-coherent modules preserves finite limits and colimits, hence is exact and induces a derived functor. The cohomology comparison for that functor identifies its cohomology objects with those coming from the source, giving `derivedQuasicoherentComparison_mem`. The subcategory `D_QCoh(𝒪_X)` is triangulated by the weak Serre property (`isTriangulated_derivedQuasicoherent`, Tag 06UP).

`derivedQuasicoherentComparisonCommShift` and `derivedQuasicoherentComparisonIsTriangulated` give compatibility with shifts and distinguished triangles. `derivedQuasicoherentComparisonCompι` identifies the composite with the ambient inclusion with the original derived inclusion. Both derived categories are instance arguments, so the statements hold at any chosen model. This file constructs the comparison; it does not prove full faithfulness or essential surjectivity.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [06VT](https://stacks.math.columbia.edu/tag/06VT) | `derivedQuasicoherentComparison` | comparison functor |
| [06VT](https://stacks.math.columbia.edu/tag/06VT) | `derivedQuasicoherentComparisonCommShift` | shift compatibility |
| [06VT](https://stacks.math.columbia.edu/tag/06VT) | `derivedQuasicoherentComparisonIsTriangulated` | exactness |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QuasiCoherent/WeakSerre/DerivedComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
