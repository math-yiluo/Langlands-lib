# Essential finite presentation and localization models

Module `StacksFrontier.RingTheory.Flat.FibreCriterionNilpotent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a compatible tower of commutative rings `R → C → S`, if `C` is finitely presented over `R` and `S` is a localization of `C` at a submonoid, `RingHom.EssentiallyOfFinitePresentation.of_isLocalization` proves that `R → S` is essentially of finite presentation. It replaces `C` by a presentation in suitable universes and transfers the tower identity.

`RingHom.EssentiallyOfFinitePresentation.comp_ringEquiv`: postcomposing a ring map essentially of finite presentation with a ring isomorphism `S ≃+* S₂` gives one again, since `S₂` is a localization of the same finitely presented algebra.

The module docstring announces a flatness criterion for locally nilpotent ideals (Tag 0CEL) and lemmas on flatness of fibres; none of these is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/FibreCriterionNilpotent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 2 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 4 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
