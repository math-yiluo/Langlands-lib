# Localization of a class of complexes through the homotopy quotient

Module `StacksFrontier.Algebra.Homology.DerivedCategory.SubcategoryLocalization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let C be an abelian category and P an isomorphism-closed class of objects of the homotopy category K(C). Its pullback `complexSubcategory P` to cochain complexes consists of those whose homotopy image satisfies P. The restricted quotient `complexSubcategoryQuotient P` is full and essentially surjective. It is a localization at the homotopy equivalences between complexes of the class (`complexSubcategoryQuotient_isLocalization`): a cylinder of a complex stays in the class because its image is isomorphic to the original in the homotopy category.

Assume further that the homotopy objects satisfying P localize onto the derived category at their quasi-isomorphisms. Then `ι_comp_Q_isLocalization` proves that the complexes satisfying the pullback condition also localize onto it at their quasi-isomorphisms. The proof composes the two localizations and identifies that composite with the restricted derived localization. The class P need not be triangulated.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/SubcategoryLocalization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
