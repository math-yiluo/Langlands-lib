# Maps to projective space from generating functions

Module `StacksFrontier.AlgebraicGeometry.SectionsToProjectiveSpace.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A tuple s of n + 1 global functions generating the unit ideal defines a map `toProjectiveSpaceAtUniverse s hs` to integral projective n-space, through Mathlib's `Proj.fromOfGlobalSections`. Evaluation (`sectionsHom`) sends the coordinate variables of `coordRing` to the functions, and generation of the unit ideal ensures that the irrelevant ideal maps onto the unit ideal (`map_irrelevant_eq_top`). The inverse image of a standard chart is the basic open of its corresponding function (`preimage_basicOpen`), these basic opens cover X (`iSup_basicOpen_eq_top`), and `resLE_toProjectiveSpaceAtUniverse` records the restriction of the morphism to that chart. The hypothesis is generation of the unit ideal of `Γ(X, ⊤)`, which is stronger than generation of `𝒪_X`.

There is also a gluing theorem, `exists_hom_of_cover`, for an open cover indexed by n + 1 elements with such tuples agreeing up to a unit on each overlap. It takes as hypotheses the propositions `HasPullbackNaturality` (naturality of the local construction under pullback) and `HasUnitInvariance` (invariance under scaling by a unit), which the file defines but does not prove, and uses them to make the local maps agree on the overlaps. The module docstring also announces a version of the morphism over a base scheme; it is not in the file.

## References

Stacks Project, Tag 01NE, Tag 01NF, Tag 01CY, Tag 01MN, and Tag 01CV.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionsToProjectiveSpace/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 25 declarations of the source file 18 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.SectionsToProjectiveSpace.toProjectiveSpace`, `Stacks.SectionsToProjectiveSpace.toProjectiveSpaceOver`, `Stacks.SectionsToProjectiveSpace.toProjectiveSpaceOverZero`, `Stacks.SectionsToProjectiveSpace.toProjectiveSpaceOverZero_fst`, `Stacks.SectionsToProjectiveSpace.toProjectiveSpaceOverZero_toIntegral`, `Stacks.SectionsToProjectiveSpace.toProjectiveSpaceOver_fst`, `Stacks.SectionsToProjectiveSpace.toProjectiveSpaceOver_snd`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
