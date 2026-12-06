# The size of a scheme

Module `StacksFrontier.AlgebraicGeometry.Size.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The size of a scheme, `Scheme.size`, is the maximum of the countable cardinal, the number of its affine opens, and the supremum of the cardinalities of the function rings of those opens. Three inequalities bound each of these ingredients by the size: `Scheme.aleph0_le_size`, `Scheme.mk_affineOpens_le_size` and `Scheme.mk_sections_le_size`, the last for the ring of sections on every affine open. All hold by construction.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Size/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 4 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.mk_stalk_le_size`, `AlgebraicGeometry.Scheme.residueField_size_le`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
