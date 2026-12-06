# Injectivity of ideal sheaf sections

Module `StacksFrontier.AlgebraicGeometry.ConormalComparison.Locality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism k : Z → U of schemes and an open W of U, `idealSheaf_section_injective` states that the inclusion of the kernel of the unit-to-pushforward structure-sheaf map is injective on sections over W. The kernel inclusion is monic, its underlying presheaf map remains monic, and a monomorphism of module presheaves is injective on each open. No comparison of conormal sheaves is asserted here: the locality isomorphisms and the restriction of quotient generators that the module docstring announces are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ConormalComparison/Locality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 1 are kept. The 10 left out are not needed by the results for which the extract is made: `Stacks.Conormal.Locality.conormalQuotientMap_restrict`, `Stacks.Conormal.Locality.conormalRestrictIso`, `Stacks.Conormal.Locality.conormalSheafRestrictIso`, `Stacks.Conormal.Locality.generator_of_le`, `Stacks.Conormal.Locality.idealSheaf_section_restrict`, `Stacks.Conormal.Locality.modulePushforward_val_map`, `Stacks.Conormal.Locality.pullbackRestrictIsoOf`, `Stacks.Conormal.Locality.unitModule_val_map`, `Stacks.Conormal.Locality.unit_comp_map_conormalRestrictIso`, `Stacks.Conormal.Locality.unit_comp_map_pullbackRestrictIsoOf`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
