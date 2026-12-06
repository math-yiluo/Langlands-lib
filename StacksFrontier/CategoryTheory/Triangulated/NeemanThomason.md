# Compact objects in a coproduct-closed full subcategory

Module `StacksFrontier.CategoryTheory.Triangulated.NeemanThomason`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a preadditive category with coproducts indexed by its morphism universe `Type v`, if a full subcategory is closed under those coproducts, an object compact in the ambient category is compact as an object of the subcategory (`isCompactObject_fullSubcategory`, for `StacksIsCompactObject`). Its inclusion is fully faithful and preserves those coproducts, so the ambient compactness test suffices. By `isCompactObject_localizingClosureGen`, this applies to a family of compact objects `G i` read inside their own localizing closure. The module docstring also announces the Neeman–Thomason description of all compact objects of that closure, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Triangulated/NeemanThomason.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 2 are kept. The 4 left out are not needed by the results for which the extract is made: `CategoryTheory.ObjectProperty.inverseImage_isStableUnderRetracts`, `CategoryTheory.ObjectProperty.isTriangulated_inverseImage`, `CategoryTheory.ObjectProperty.localizingClosure_inf_isCompactObject_eq_triangEnvelope`, `CategoryTheory.ObjectProperty.triangEnvelope_obj_of_triangEnvelope_localizingClosureGen`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
