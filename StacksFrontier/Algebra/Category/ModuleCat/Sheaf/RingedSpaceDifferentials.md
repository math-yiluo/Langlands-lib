# Pushforward of modules preserves zero morphisms

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedSpaceDifferentials`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism `f : X ⟶ Y` of ringed spaces in universes `RingedSpace.{u,u}`, `Stacks.Sheaves.RingedSpaceDifferentials.modulePushforward_preservesZeroMorphisms` states that the pushforward of sheaves of modules in universe `u` sends each zero morphism to zero. The equality is checked on sections of the underlying presheaves, where it holds definitionally.

The module docstrings also discuss relative differentials, their comparison maps and the transitivity sequence, which are not constructed here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedSpaceDifferentials.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 61 declarations of the source file 1 are kept. The 60 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 4 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 4 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
