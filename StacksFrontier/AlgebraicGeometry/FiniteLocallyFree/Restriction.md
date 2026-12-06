# Finite local freeness of module sheaves is local on the base

Module `StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Restriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Pointwise finite local freeness, `Scheme.Modules.IsFiniteLocallyFree`, means that each point has an open neighbourhood where the sheaf is free on a finite index type. The isomorphism `stacksRestrictFreeIso` identifies the restriction along an open immersion of the free sheaf on I with the free sheaf on I. The lemma `IsFiniteLocallyFree.restrict` uses this to restrict a finite locally free module along any open immersion, and `IsFiniteLocallyFree.of_iso` transports the property across an isomorphism of sheaves of modules.

In the other direction, `isFiniteLocallyFree_of_iSup_eq_top` glues the property along a cover of the scheme by opens. A trivializing neighbourhood V inside a cover member U is replaced by its image in the base; the two open immersions have the same range, and the private `restrictIsoRestrictOfRangeEq` compares the restrictions along them. Finally `pushforwardIsoRestrict` identifies the direct image along an isomorphism of schemes with restriction along its inverse, giving `IsFiniteLocallyFree.pushforward_of_iso`.

The gluing statement for a family of open immersions from arbitrary schemes, announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FiniteLocallyFree/Restriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_of_isOpenImmersion_cover`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.Scheme.Modules.restrictFreeIso` is `AlgebraicGeometry.Scheme.Modules.stacksRestrictFreeIso` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
