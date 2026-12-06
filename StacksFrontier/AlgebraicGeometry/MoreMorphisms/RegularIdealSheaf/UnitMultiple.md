# Multiplying individual generators by units

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularIdealSheaf.UnitMultiple`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The ideal attached to a list enumerating a finite family is the span of that family (`ofList_ofFn_eq_span_range`). Multiplying its entries by units leaves the span unchanged (`span_range_unit_mul`), by the inverse units for the reverse containment. It also preserves weak regularity (`isWeaklyRegular_ofFn_unit_mul`): each preceding ideal is unchanged and multiplication by a unit does not affect injectivity on the corresponding quotient. The module docstring also announces a change-of-scalars statement for regular sequences; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/RegularIdealSheaf/UnitMultiple.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.RegularIdealSheaf.isRegular_map_algebraMap_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
