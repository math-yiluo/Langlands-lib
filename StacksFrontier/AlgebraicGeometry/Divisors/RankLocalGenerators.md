# Transporting a free sheaf’s generators across an isomorphism

Module `StacksFrontier.AlgebraicGeometry.Divisors.RankLocalGenerators`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a site with weak sheafification of abelian-group presheaves and the locally bijective characterization of sheafification equivalences, let `free A ≅ N` be an isomorphism of module sheaves. The theorem `isIso_generatingSections_ofEpi` says that transporting the free sheaf's tautological generating sections to `N` gives an invertible evaluation map. This map is the composite of the original free evaluation isomorphism and the given isomorphism. No finiteness hypothesis is needed. The packaging of a trivialising cover as local generator data and the resulting criteria for finite local freeness, of a given rank or not, which the module docstring announces, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/RankLocalGenerators.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.isFiniteLocallyFreeOfRank_of_free_iso`, `Stacks.SheafOfModules.isFiniteLocallyFree_of_free_iso`, `Stacks.SheafOfModules.localGeneratorsDataOfFreeIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
