# The image–pullback adjunction on subobjects

Module `StacksCore.CategoryTheory.Subobject.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X ⟶ Y` in a category with images and pullbacks. For a subobject `X'` of `X` and a subobject `Y'` of `Y`, `CategoryTheory.Subobject.exists_le_iff_le_pullback` states that the direct image of `X'` lies in `Y'` if and only if `X'` lies in the pullback of `Y'` along `f`. It is the Galois connection given by Mathlib's adjunction `Subobject.existsPullbackAdj f` between direct image and pullback.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksCore/CategoryTheory/Subobject/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `CategoryTheory.Subobject.isIso_of_mk_eq_mk`, `CategoryTheory.Subobject.map_arrow_mk_ofLE`, `CategoryTheory.Subobject.orderIsoCongr`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
