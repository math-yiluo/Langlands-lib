# Equality transport on submodules

Module `StacksFrontier.RingTheory.LocalCohomology.SectionsIso.CechHomology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`eqToHom_submodule_coe`: for submodules `P = Q` of an `R`-module `X` (in `ModuleCat`), the isomorphism `eqToHom` between `ModuleCat.of R P` and `ModuleCat.of R Q` does not change the underlying element in `X`. The proof is by substitution. The naturality of the degree-zero cohomology of the Čech cone, which the module docstring announces, is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalCohomology/SectionsIso/CechHomology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.LocalCohomology.cechComplementHomologyZeroEquivKer_naturality`, `Stacks.LocalCohomology.cechComplementHomologyZeroIsoCycles_hom_naturality_apply`, `Stacks.LocalCohomology.cechCyclesOneIsoKer_hom_coe`, `Stacks.LocalCohomology.cechCyclesOneIsoKer_hom_naturality`, `Stacks.LocalCohomology.extendedCechCyclesOneIso_hom_naturality`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
