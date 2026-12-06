# Raising the universe of the sections of a module sheaf

Module `StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.SectionUniverseLiftColimits`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`SheafOfModules.uliftForPresentationFunctor` lifts the universe of the section modules of a sheaf of modules, from `m` to `max t m`, while keeping the same site and ring sheaf. Its action on morphisms applies the corresponding sectionwise lifts. The instance `preservesZeroMorphisms_uliftForPresentationFunctor` states that this functor preserves zero morphisms. The module docstring also announces preservation of colimits and the transfer of global presentations and quasi-coherence, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/SectionUniverseLiftColimits.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 2 are kept. The 15 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
