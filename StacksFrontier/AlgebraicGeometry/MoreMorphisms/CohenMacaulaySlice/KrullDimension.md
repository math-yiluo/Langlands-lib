# Maximal-length regular sequences give zero-dimensional quotients

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.CohenMacaulaySlice.KrullDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a Noetherian local ring, the quotient by a regular sequence whose length equals the Krull dimension has dimension zero (`Stacks.AlgebraicGeometry.ringKrullDim_quotient_eq_zero_of_isRegular`). This follows from the dimension formula subtracting the length of a regular sequence. A nonzero quotient ring of the original ring in which that sequence vanishes also has dimension zero (`ringKrullDim_eq_zero_of_surjective_of_forall_eq_zero`): it is a quotient of the zero-dimensional ring and nontriviality supplies the lower bound.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/CohenMacaulaySlice/KrullDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
