# Fibre dimension on the smooth locus

Module `StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.GenericFibreSpreading`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X ⟶ S` be locally of finite presentation. For each point of its smooth locus, `exists_open_forall_fiberDimensionAt_eq_of_mem_smoothLocus` supplies an open neighbourhood and a natural number `n` such that the topological Krull dimension of the fibre at every point of that neighbourhood is `n`. It uses a smooth open neighbourhood of fixed relative dimension inside the smooth locus and invariance of fibre dimension under open immersion.

Intersecting with the smooth locus gives `isOpen_setOf_mem_smoothLocus_fiberDimensionAt_eq`: the points where `f` is smooth and its fibre has dimension `n` there form an open set. This is dimension at a point of the fibre, not the dimension of the entire fibre. The spreading of an elementary fibration from the generic fibre, announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GoodNeighbourhood/GenericFibreSpreading.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.apply_mem_of_comp_eq_comp_ι`, `AlgebraicGeometry.exists_isElementaryFibration_of_genericFibre`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
