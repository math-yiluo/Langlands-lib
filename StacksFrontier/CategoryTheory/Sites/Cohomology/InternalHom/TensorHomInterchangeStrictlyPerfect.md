# Tensor–Hom interchange at a strictly perfect source

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.TensorHomInterchangeStrictlyPerfect`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For arbitrary complexes A and I, `tensorHomInterchange_quasiIso_of_isFiniteFreeSummand` states that the tensor–Hom interchange map `Tot(A ⊗ SheafHom(N, I)) ⟶ SheafHom(N, Tot(A ⊗ I))` is a quasi-isomorphism when N has only finitely many nonzero terms and each term is a direct summand of a finite free module. The single-degree case follows from the comparison for the unit, passage to finite powers by induction on the rank (`tensorHomInterchange_single_quasiIso_of_unitPower`) and the retract argument (`tensorHomInterchange_single_quasiIso_of_isFiniteFreeSummand`).

For the induction, separate off the lowest nonzero term by a degreewise split short exact sequence of complexes. `tensorTotalShortComplex` applies `Tot(A ⊗ −)` to such a sequence, and `tensorTotalTermwiseSplitting` shows it stays degreewise split, so it is short exact (`tensorTotalShortComplex_shortExact`); the splitting maps do not have to commute with differentials. The internal-Hom row is split in the same way, and two out of three for the resulting morphism of short exact rows gives `tensorHomInterchange_quasiIso_of_degreewiseSplit`. Induction on the width of a window containing the support proves the bounded case `tensorHomInterchange_quasiIso_of_bounded`, from which the main result follows. This is the strictly perfect case in the internal-Hom source slot.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/TensorHomInterchangeStrictlyPerfect.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
