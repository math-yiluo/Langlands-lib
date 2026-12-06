# Changing module universes in local cohomology

Module `StacksFrontier.RingTheory.Dualizing.LocalCohomologyNoetherian.UniverseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`primaryComponentUliftEquiv` identifies the submodules of elements killed by some power of `I` before and after lifting the universe of a module over a commutative ring `A`. If `A` is Noetherian, `I` is finitely generated and this submodule is the sections with support in `V(I)`. `sectionsWithSupportUliftIso` gives the resulting module isomorphism, natural in the module, and `sectionsWithSupportUliftComplexIso` applies it degreewise; `powerTorsionComplexIsoSectionsWithSupportIn` identifies the termwise `I`-power-torsion subcomplex with the termwise supported sections.

`derivedSectionsWithSupportInHomologyIsoOfKInjective` computes cohomology of derived sections with support on a K-injective representative. `localCohomologyWithSupportInHomologyIso` compares this supported cohomology with the cohomology of `localCohomology A I K`, the `I`-power-torsion subcomplex of the chosen K-injective representative. For a module in degree zero, `localCohomologyUliftIso` then identifies supported cohomology of its lift in any degree `i ∈ ℤ` with the lift of that power-torsion cohomology in the original universe. The proof chooses a bounded-below injective resolution, lifts it to another such resolution, and uses the termwise comparison and exactness of universe lifting on cohomology (`uliftHomologyIso`).

Conversely, `localCohomologyShrinkIso` compares supported cohomology of a larger-universe module with lifted cohomology of its small model; it requires that the module be small in the ring universe. See [Stacks 0954](https://stacks.math.columbia.edu/tag/0954) and [0EF4](https://stacks.math.columbia.edu/tag/0EF4).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/LocalCohomologyNoetherian/UniverseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
