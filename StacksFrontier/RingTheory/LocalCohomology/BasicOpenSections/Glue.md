# Gluing locally fractional module sections

Module `StacksFrontier.RingTheory.LocalCohomology.BasicOpenSections.Glue`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a commutative ring and M an A-module; names are in the namespace `Stacks.LocalCohomology`. For opens V ⊆ U of Spec A, `moduleSectionsRestrict` is the A-linear restriction of locally fractional sections; it commutes with the constant-fraction map (`moduleSectionsRestrict_comp_moduleSectionsMk`). For any family of opens Vᵢ, `compatibleModuleSections` is the submodule of families (sᵢ) whose values agree at every prime lying in two members, and `moduleSectionsCoverEquiv` is the A-linear isomorphism from the sections on ⨆ᵢ Vᵢ onto these families, given by restriction (`moduleSectionsCoverRestrict`).

Injectivity holds because a section is determined pointwise by its restrictions. For surjectivity, the glued value at a point is the value of any member containing it; compatibility makes the choice irrelevant, and a fractional presentation of that member near the point serves for the glued section. The cover need not be finite or made of basic opens, and the universe of M is independent of that of A. The module docstring cites Stacks Tags 01HR and 08D0.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalCohomology/BasicOpenSections/Glue.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
