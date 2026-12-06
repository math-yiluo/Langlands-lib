# Testing orthogonality on shifts of generators

Module `StacksFrontier.CategoryTheory.Triangulated.LocalObjects`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a pretriangulated category, by `rightOrthogonal_localizingClosure_iff`, an object `Y` lies in the right orthogonal of the localizing closure `P.stacksLocalizingClosure` of a property `P` exactly when every map `X⟦n⟧ ⟶ Y` is zero for `X` satisfying `P` and every integer `n`. It combines `rightOrthogonal_localizingClosure_apply` (the right orthogonals of the localizing closure and of the shift closure of `P` agree) with `rightOrthogonal_shiftClosure_iff`. One implication holds since the closure contains these shifts. For the other, the right orthogonal of the shifts of `P` is stable under shifts, so every object of `P` is left orthogonal to all shifts of `Y`; that left orthogonal is closed under the operations defining the localizing closure, which therefore lies in it.

The module docstring also announces a primed form of the criterion and results on the localization at the localizing closure; they are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Triangulated/LocalObjects.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 3 are kept. The 5 left out are not needed by the results for which the extract is made: `CategoryTheory.ObjectProperty.forall_shift_hom_eq_zero_iff`, `CategoryTheory.ObjectProperty.isLocal_trW_localizingClosure`, `CategoryTheory.ObjectProperty.map_bijective_of_rightOrthogonal_localizingClosure`, `CategoryTheory.ObjectProperty.rightOrthogonal_localizingClosure`, `CategoryTheory.ObjectProperty.rightOrthogonal_localizingClosure_iff'`.
- 6 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
