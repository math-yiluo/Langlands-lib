# Local trivializations and stalk bases

Module `StacksFrontier.AlgebraicGeometry.Flatness.Flattening.FreeRankStalkBasis`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If F is finite locally free of rank r near x in X, then for any prescribed open V containing x, `AlgebraicGeometry.exists_restrict_iso_free_le_of_freeAtPointOfRank` gives an open W ⊆ V containing x with F|_W free of rank r. Intersect a witnessing neighborhood with V and choose a local trivialization there. `AlgebraicGeometry.nonempty_basis_stalk_of_freeAtPointOfRank` gives an 𝒪_{X,x}-basis of F_x indexed by Fin r: the trivialization supplies a free presentation on a neighborhood, whose stalk identifies with the finite free module by the stalk comparison.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Flattening/FreeRankStalkBasis.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
