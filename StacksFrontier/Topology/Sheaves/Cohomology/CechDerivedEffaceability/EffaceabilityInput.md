# Components of an isomorphism of δ-functors

Module `StacksFrontier.Topology.Sheaves.Cohomology.CechDerivedEffaceability.EffaceabilityInput`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For preadditive categories A and B and an isomorphism α : F ≅ G of δ-functors from A to B (the library's `DeltaFunctor`, the category of Tag 010R), `CategoryTheory.DeltaFunctor.appIso α n` is the isomorphism of functors Fⁿ ≅ Gⁿ formed by the degree-n components of α and of its inverse. It is an isomorphism because composition and identities of δ-functor morphisms are computed componentwise. The simp lemmas `appIso_hom` and `appIso_inv` give its two maps.

The module docstring describes effaceability of the Čech δ-functor as an input of Tag 01EN, with results on Čech cohomology and effacements; none of them is in the file, which holds only `appIso`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/CechDerivedEffaceability/EffaceabilityInput.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 3 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.CechEffaceable.cechDeltaFunctor_isUniversal`, `Stacks.Cohomology.CechEffaceable.cechDeltaIsoRightDerived`, `Stacks.Cohomology.CechEffaceable.cechDeltaIsoRightDerived_app_zero`, `Stacks.Cohomology.CechEffaceable.effaceable_of_exists_mono`, `Stacks.Cohomology.CechEffaceable.effaceable_of_isZero_injective`, `Stacks.Cohomology.CechEffaceable.effacement`, `Stacks.Cohomology.CechEffaceable.isZero_cechCohomology_iff_exactAt`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
