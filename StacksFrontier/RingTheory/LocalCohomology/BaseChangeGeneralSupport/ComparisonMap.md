# Derived scalar extension for an exact extension functor

Module `StacksFrontier.RingTheory.LocalCohomology.BaseChangeGeneralSupport.ComparisonMap`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Stacks.LocalCohomology.derivedExtensionScalarsIsoMapDerivedCategory`: let f : A → B be a map of commutative rings such that extension of scalars `ModuleCat.extendScalars f` (on modules in universe `max u uB v`) preserves finite limits, as it does for flat f. Then the total derived extension of scalars `(derivedExtensionScalarsGeneral f).functor` is naturally isomorphic to the functor that extension of scalars induces termwise on derived categories (`mapDerivedCategory`).

Since the termwise functor preserves quasi-isomorphisms, its induced functor on derived categories is a left derived functor of it; the isomorphism is the uniqueness of left derived functors. The derived category is `HasDerivedCategory.standard`.

The module docstring announces the change-of-rings map Γ_T(M) ⊗_A B → Γ_{T'}(M ⊗_A B) on sections with support and its derived comparison; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalCohomology/BaseChangeGeneralSupport/ComparisonMap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 1 are kept. The 23 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 3 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
