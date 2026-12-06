# Linear dependence of sections on the parameter vector

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniCommonZeroSet`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a linear system D over a field k on X, `Stacks.Bertini.FamilyDivisors.baseScalar` sends `c ∈ k` to the corresponding global function via the structure morphism. The section attached to cw is that function times the section attached to w (`sectionOf_smul`). The section assignment also preserves addition and zero (`sectionOf_add`, `sectionOf_zero`). These are the linearity identities of the section map.

The module docstring describes divisors of the linear system, their common zero locus and its trace on a trivializing chart; the file contains none of the definitions and results it lists.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BertiniCommonZeroSet.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 25 declarations of the source file 4 are kept. The 21 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
