# Freeness on an open surjective over the base

Module `StacksFrontier.AlgebraicGeometry.Blowup.StrictTransformProblem.FreeOnSurjectiveOpen`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For g : Y ⟶ T and a module G on Y, `FreeOnSurjectiveOpen g G` means that g is flat and that there is an open V ⊆ Y whose image under g is all of T and at every point of which G is free of some finite rank (`FreeAtPointOfRank`), the rank allowed to vary. `FreeOnSurjectiveOpen.map` and `freeOnSurjectiveOpen_iff_of_iso` carry the condition across an isomorphism of pairs. `freeOnSurjectiveOpen_of_cover` checks it on an open cover of the base indexed by a type in `Type`: flatness is local on the target, and the witnessing open is the union of the images of the local ones.

For quasi-coherent G and ideal sheaf data I on T, `freeOnSurjectiveOpen_sheaf` gives the condition for the projection of Y ×_T Bl_I(T) to the blowup (`AlgebraicGeometry.blowUp`) with the strict transform of G. The open is the inverse image of V; freeness there is `freeAtPointOfRank_strictTransformSheaf` (Tag 080F part (2), on the source), and surjectivity holds because a point of the fibre product lies over any compatible pair of points. For flat g the strict transform of Y is the whole fibre product (Tag 080F part (1)), so `freeOnSurjectiveOpen_strictTransform_iff_sheaf` identifies the condition for `Stacks.Blowup.strictTransformMap` and `Stacks.Blowup.strictTransformModule` with the one on the fibre product, through `Stacks.Blowup.strictTransformIso`. `freeOnSurjectiveOpen_strictTransform` combines the two: the condition survives the strict transform along any blowup, for quasi-coherent G.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/StrictTransformProblem/FreeOnSurjectiveOpen.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
