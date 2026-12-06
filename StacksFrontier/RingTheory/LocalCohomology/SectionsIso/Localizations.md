# Sections on the standard opens of a Čech cover

Module `StacksFrontier.RingTheory.LocalCohomology.SectionsIso.Localizations`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finite family `f : Fin r → R`, `cechBasicOpen f t` is the open D(∏ᵢ∈ₜ fᵢ) of Spec R attached to a set `t` of indices. A prime lies in it precisely when it lies in every D(fᵢ) for i ∈ t (`mem_cechBasicOpen_iff`), so adding indices shrinks the open. If `Ideal.span (Set.range f) = I`, the singleton opens cover Spec R minus V(I) (`complementZeroLocus_eq_iSup_cechBasicOpen`).

`cechSectionsEquiv` identifies the sections of the module sheaf M̃ on `cechBasicOpen f t` with the localization `Cech.cechMod f M t`; it sends the section induced by m to m/1. `cechSectionsEquiv_restrict`: for s ⊆ t, the equivalence turns restriction of sections into the Čech transition map `Cech.cechι`. The proof notes that both composites are linear maps out of a localization of M that agree on the fractions m/1.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalCohomology/SectionsIso/Localizations.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
