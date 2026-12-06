# Compatible global sections and the whole open

Module `StacksFrontier.AlgebraicGeometry.SectionExtension.Multiplication`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of modules M on a ringed space X, `sectionsOfTop_eval_top_self` shows that evaluating a compatible family s on X and forming all restrictions gives back s. The proof compares both families on every open using the compatibility axiom for the inclusion into X. No invertibility or local stalk-ring hypothesis is needed.

The module docstring announces a sectionwise multiplication of sections of tensor powers of an invertible sheaf and its properties, none of which is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionExtension/Multiplication.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 26 declarations of the source file 1 are kept. The 25 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
