# Comparing module sheaves on a scheme and its underlying ringed space

Module `StacksFrontier.AlgebraicGeometry.SchemeModulesSpelling.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The ring sheaf of a scheme, expressed as a ring sheaf on its underlying ringed space, gives the same sheaves of modules. `toModules` reads a module in the ringed-space spelling as an object of `X.Modules`; it is the identity. `stalkModule_eq` identifies the two module structures on a stalk over the local ring. Consequently `nonvanishingLocus_eq` shows that the nonvanishing locus of a restriction-compatible family of sections, computed on the ringed space, is the scheme's nonvanishing locus of its section on the top open; the comparison checks membership in the maximal-ideal multiple of the stalk module. `tensorSheafIsoMonoidal` identifies the monoidal product on scheme modules with the tensor product sheaf at the spelling over the section site.

The module docstring also announces transports of finite type, finite presentation, quasi-coherence and invertibility between the two spellings, and instances of a graded section calculus; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SchemeModulesSpelling/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 29 declarations of the source file 5 are kept. The 24 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
