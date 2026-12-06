# Multiplication by a nonvanishing section

Module `StacksFrontier.AlgebraicGeometry.AmpleCharacterization.ClauseFive`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a section `s ∈ Γ(X, M)`, `unitHom` gives the corresponding morphism from the tensor unit. The identity `mulSec_unitHom` says right tensoring by that morphism acts on a section `t ∈ Γ(U, F)` by the tensor of t with `s|_U`. This is the formula for the tensor comparison on sections.

If M is invertible and s is nonvanishing at every point of an open W containing x, `bijective_mapFun_mulRight_unitHom` proves that `F_x → (F ⊗ M)_x` induced by multiplication by s is bijective. The proof chooses a tensor inverse of M and applies the corresponding stalk bijectivity for a section given as a morphism out of the unit. The separate lemma `bijective_mapFun_of_iso` gives bijectivity on stalks for any module isomorphism. The canonical twist maps and clauses (5) and (6) of Tag 01Q3 announced in the module docstring are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AmpleCharacterization/ClauseFive.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 4 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.AmpleCharacterization.app_monoidalUnitSection_unitHom`, `Stacks.AmpleCharacterization.comp_mulRight`, `Stacks.AmpleCharacterization.exists_mem_range_twistHom`, `Stacks.AmpleCharacterization.iSup_range_twistHom_eq_top_of_isAmple`, `Stacks.AmpleCharacterization.iSup_range_twistHom_ideal_eq_top_of_isAmple`, `Stacks.AmpleCharacterization.negTensorCancelIso`, `Stacks.AmpleCharacterization.twistHom`, `Stacks.AmpleCharacterization.whiskerRight_twistHom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
