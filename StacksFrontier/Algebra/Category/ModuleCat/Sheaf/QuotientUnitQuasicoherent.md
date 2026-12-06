# Quotients of the structure sheaf by locally generated submodules

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.QuotientUnitQuasicoherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of rings R on a site and a morphism f : M → R of module sheaves, `Stacks.SheafOfModules.presentationCokernelToUnit` uses the single generator 1 for coker(f) and the images of a specified family of generators of M as relations. The map from the free module on those generators is epic onto M, so the presentation follows from the universal property of the cokernel.

Given local generating data for M, `isQuasicoherent_cokernel_toUnit` gives quasi-coherence of coker(f). On each member of the cover it applies the presentation and transports the result along the cokernel comparison for restriction to the slice. The site, rings and modules have one universe, with sheafification for abelian groups and locally bijective maps as the maps it inverts. The quasi-coherence theorem also assumes these conditions on slices and binary products on the site.

References: [Stacks Project, Tag 01BD](https://stacks.math.columbia.edu/tag/01BD) and [Tag 01IN](https://stacks.math.columbia.edu/tag/01IN).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/QuotientUnitQuasicoherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
