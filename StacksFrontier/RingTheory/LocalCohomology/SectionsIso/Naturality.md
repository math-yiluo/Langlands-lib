# Naturality of the Čech comparison with sections

Module `StacksFrontier.RingTheory.LocalCohomology.SectionsIso.Naturality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A module map M→N acts on the sections of the associated sheaves, commutes with restriction, and sends the section induced by m to the section induced by its image. On a principal open, `cechSectionsEquiv_comp_moduleSectionsMap` intertwines this action with the localization of the module map, by localization extensionality on the original module.

The map on degree-one cochains acts by the localized map in each singleton coordinate and preserves the kernel of the differential. When the family generates I, `kerCechDOneEquivComplementGlobalSections_naturality` proves that the kernel-to-sections comparison on Spec R minus V(I) commutes with the module map. Indeed the restrictions to all singleton opens agree by the pointwise comparisons, and these opens cover the complement.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalCohomology/SectionsIso/Naturality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 12 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.LocalCohomology.moduleSectionsRestrict_restrict`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
