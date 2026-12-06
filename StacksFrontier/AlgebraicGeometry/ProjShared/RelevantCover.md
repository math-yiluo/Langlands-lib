# Positive-degree basic neighbourhoods on Proj

Module `StacksFrontier.AlgebraicGeometry.ProjShared.RelevantCover`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a natural-number-graded commutative ring A, `exists_homogeneous_pos_notMem` finds a positive-degree homogeneous element outside any relevant homogeneous prime. Given a point x in an open U of Proj A, `exists_basicOpen_homogeneous_le` finds a basic open defined by such an element containing x and contained in U.

Starting with any basic neighbourhood, the proof extracts a homogeneous component that is outside the prime and multiplies it by a positive-degree homogeneous element outside the prime, to make its degree positive. This provides the pointwise basis refinement for the standard opens described in Tag 01M5. The module docstring also announces that these opens cover Proj A and form a basis of its topology; those statements are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjShared/RelevantCover.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 2 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjShared.eq_iSup_basicOpen_homogeneous`, `Stacks.AlgebraicGeometry.ProjShared.iSup_basicOpen_homogeneous_eq_top`, `Stacks.AlgebraicGeometry.ProjShared.isBasis_basicOpen_homogeneous`, `Stacks.AlgebraicGeometry.ProjShared.mem_iSup_basicOpen_homogeneous_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
