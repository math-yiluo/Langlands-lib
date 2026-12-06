# Quasi-coherent objects of the derived category of module presheaves

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.ModulesOnACategory.BrownRepresentability`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a presheaf O of rings on a category, presheaves of O-modules form a Grothendieck abelian category, so their derived category `DMod O` exists (`derivedPresheafCategory`). Evaluation at U is exact and induces `RGamma` with values in the derived category of modules over O(U). Along a restriction ring map O(V)→O(U), the resulting derived restriction (`restrictionMap`, assembled in `restrictionNatTrans`) is a map from sections at V to sections at U with scalars restricted back to O(V) (`DRestrict`).

The datum `BaseChangeData` supplies a left adjoint to derived restriction of scalars along each such map, with its functoriality data. Transposing the derived restriction gives `comparison`, natural in the derived object. The condition `IsQC` requires each comparison to be invertible, and `QC` is the corresponding full subcategory (Tag 0GYV). The module docstring also announces morphisms of sites to a final object, the joint conservativity of the functors `RGamma`, and the equivalence of `D(O(X))` with `QC` for a final object X (Tag 0H0R), which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/BrownRepresentability.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 49 declarations of the source file 29 are kept. The 20 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
