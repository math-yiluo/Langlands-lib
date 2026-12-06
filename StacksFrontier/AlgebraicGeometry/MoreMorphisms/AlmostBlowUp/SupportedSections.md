# Sections supported on a closed subset

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.AlmostBlowUp.SupportedSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `F` be a sheaf of modules on a scheme `X`. `section_map_eq_zero_iff_germs`: a section of `F` over `U` restricts to zero on an open `W ⊆ U` if and only if all its germs at points of `W` vanish. One direction follows from compatibility of germs with restriction; in the other direction vanishing of each germ gives a neighborhood of vanishing, and separatedness of the sheaf gives zero. Hence, by `supported_iff_restrict_eq_zero`, sections supported on a closed subset `Z` are exactly the kernel on sections of the restriction-adjunction unit for its open complement. The module docstring also announces the ideal sheaf of sections supported on a closed subset; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/AlmostBlowUp/SupportedSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.supportedSectionsIdeal`, `AlgebraicGeometry.supportedSectionsIdeal_ideal`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
