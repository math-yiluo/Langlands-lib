# Division by a section on its nonvanishing open

Module `StacksFrontier.AlgebraicGeometry.NonvanishingSpelling.Trivialize`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let s be a global section of an invertible module M on a scheme. For any open W contained in its nonvanishing open, `bijective_smul` shows that multiplying by s restricted to W is a bijection from the functions on W to the sections of M there. `existsUnique_smul_eq` states that every such section is a unique scalar multiple of s restricted to W.

The proof transports the ringed-space statement by identifying the nonvanishing opens and expressing the global section as its compatible family of restrictions. This is the sectionwise form of trivialization in Tag 01CY; the statements are on sections; the isomorphism of sheaves announced in the module docstring is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/NonvanishingSpelling/Trivialize.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 2 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.NonvanishingSpelling.isIso_over_nonvanishingOpen`, `Stacks.NonvanishingSpelling.isIso_over_of_le`, `Stacks.NonvanishingSpelling.unitHom_app`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
