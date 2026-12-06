# Nonvanishing of local sections under pullback and restriction

Module `StacksFrontier.AlgebraicGeometry.Divisors.NonvanishingLocusRestrict`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a section s of a module M on an open U, `nonvanishingLocusOn` is the set of x in U where the germ is outside 𝔪_x M_x; for U = ⊤ it is the nonvanishing locus of a global section (`nonvanishingLocusOn_top`). For any scheme morphism i, `mem_maximalSmul_germ_pullbackUnit_iff` proves that membership in the maximal-ideal submodule is preserved and reflected by pulling back the local section. The stalk comparison is extension of scalars along a local ring map; on fibres this is extension of residue fields, which detects a zero vector.

The map `restrictSection` views a section over U as a global section of the pulled-back module on the open subscheme, through the unit of the module-pullback adjunction. `pullbackUnit_eq_restrictIsoPullback_hom_app` identifies that unit with Mathlib's restriction-versus-pullback isomorphism on sections, so that `restrictSection` and the imported `sectionOfRestrictGlobalSection` are mutually inverse (`sectionOfRestrictGlobalSection_restrictSection`, `restrictSection_sectionOfRestrictGlobalSection`). The identity `nonvanishingLocus_restrictSection` identifies the nonvanishing locus of the resulting section with the inverse image of the original local locus, and `mem_nonvanishingLocus_iff_of_sectionOfRestrictGlobalSection` states this pointwise for an arbitrary global section of the pulled-back module. No invertibility of M is needed for these set-theoretic criteria. The preimage formula for the locus of a section over an open along an arbitrary morphism, and the set form of the last statement, which the module docstring announces, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/NonvanishingLocusRestrict.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 18 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.NonvanishingLocusRestrict.nonvanishingLocus_eq_preimage_of_sectionOfRestrictGlobalSection`, `Stacks.NonvanishingLocusRestrict.preimage_nonvanishingLocusOn`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
