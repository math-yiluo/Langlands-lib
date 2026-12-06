# Finite local freeness and trivializations on smaller opens

Module `StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFree.Local`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`restrictFreeIso` identifies the restriction of a free module sheaf along an open immersion with the free sheaf on the same indices. `restrictIsoFreeComp` carries a trivialization through a further open immersion, and `nonempty_restrictIsoFree_of_range_subset` does the same when only containment of the open images is given, by factoring the smaller immersion through the larger. Finite local freeness is invariant under isomorphism by transporting neighbourhood trivializations.

`isFiniteLocallyFree_iff_pointwise` expresses finite local freeness of a morphism as affineness together with the existence, near each target point, of a finite free trivialization of the direct image of the structure sheaf. The only Zariski-locality theorem in the file is `isAffineHom_isZariskiLocalAtTarget`, for affineness; the module docstring announces that finite local freeness of sheaves of modules and of morphisms is local on the target, with comparison isomorphisms for direct images, and these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/FiniteLocallyFree/Local.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 6 are kept. The 9 left out are not needed by the results for which the extract is made: `Stacks.Modules.isFiniteLocallyFree_localGenerators_of_iSup_eq_top`, `Stacks.Modules.isFiniteLocallyFree_of_iSup_eq_top`, `Stacks.Modules.isFiniteLocallyFree_of_openCover`, `Stacks.Modules.isFiniteLocallyFree_restrict`, `Stacks.Modules.nonempty_restrictIsoFree_image`, `Stacks.Morphisms.isAffineHom_respectsIso`, `Stacks.Morphisms.pushforwardIsoRestrictInv`, `Stacks.Morphisms.pushforwardStructureSheafIsoUnit`, `Stacks.Morphisms.pushforwardStructureSheafRestrictIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
