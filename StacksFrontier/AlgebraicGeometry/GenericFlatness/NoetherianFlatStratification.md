# Finite type of ideal sheaves on locally Noetherian schemes

Module `StacksFrontier.AlgebraicGeometry.GenericFlatness.NoetherianFlatStratification`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a locally Noetherian scheme S and quasi-coherent ideal sheaf I, `AlgebraicGeometry.Scheme.IdealSheafData.isFiniteType_of_isLocallyNoetherian` gives finite type of I. On each affine open the coordinate ring is Noetherian, so the corresponding ideal is finitely generated. The result needs local Noetherianity only. The generic flatness step and the flat stratification over a Noetherian base announced in the module docstring are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GenericFlatness/NoetherianFlatStratification.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 1 are kept. The 8 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.HasFlatStratification.of_finitePresentation_of_isNoetherian`, `AlgebraicGeometry.HasFlatStratification.of_isNoetherian`, `AlgebraicGeometry.Scheme.IdealSheafData.exists_mem_stratum_of_isThickening`, `AlgebraicGeometry.Scheme.IdealSheafData.exists_mem_support_notMem_support`, `AlgebraicGeometry.exists_dense_open_flat_pullback_vanishingIdeal`, `AlgebraicGeometry.exists_flat_strata_of_closeds`, `AlgebraicGeometry.exists_lt_closeds_of_dense_isOpen`, `AlgebraicGeometry.flat_pullback_comp_of_flat_resLE`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
