# Transferring finite-rank freeness on opens

Module `StacksFrontier.AlgebraicGeometry.Flatness.Flattening.GenericFibrePointFreeness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If x belongs to an open U of X and the slice-site module `F.over U` is isomorphic to the free module of rank n, `AlgebraicGeometry.freeAtPointOfRank_of_over_iso_free` proves `FreeAtPointOfRank F x n`. The slice-site trivialization is carried to restriction to the open subscheme and then to pullback along its inclusion. `AlgebraicGeometry.freeAtPointOfRank_of_opens` passes from an open subscheme W to X: if the pullback of F to W is free of rank n near a point x of W, then F is free of rank n near the image of x in X, with the image in X of the witnessing open as the new witness.

The results on generic points of fibres of a smooth morphism and the freeness statement of Tag 080Q, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Flattening/GenericFibrePointFreeness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 2 are kept. The 7 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_freeAtPointOfRank_of_isFlatOverAt`, `AlgebraicGeometry.flat_fiber_stalk_of_isGenericPoint`, `AlgebraicGeometry.isField_stalk_of_isGenericPoint`, `AlgebraicGeometry.isGenericPoint_asFiber`, `AlgebraicGeometry.isGenericPoint_asFiber_comp_ι`, `AlgebraicGeometry.isGenericPoint_univ_preimage_of_isEmbedding`, `AlgebraicGeometry.isGenericPoint_univ_subtype_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 4 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
