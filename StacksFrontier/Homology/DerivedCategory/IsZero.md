# Detecting zero objects by cohomology

Module `StacksFrontier.Homology.DerivedCategory.IsZero`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`CategoryTheory.Limits.isZero_iff_isIso_zero`: in a category with zero morphisms and a zero object, an object Y is zero exactly if the zero morphism Y ⟶ 0 is an isomorphism.

`DerivedCategory.isZero_iff_forall_isZero_homology`: for an abelian category C with `HasDerivedCategory C`, an object X of the derived category is zero precisely if `Hⁿ(X)` is zero for every n : ℤ. The proof applies the first result to X ⟶ 0 and Mathlib's `DerivedCategory.isIso_iff`, by which a morphism is an isomorphism exactly when it induces isomorphisms on all cohomology objects; since `Hⁿ(0)` is zero, the induced zero morphism `Hⁿ(X) ⟶ Hⁿ(0)` is an isomorphism exactly when `Hⁿ(X)` is zero.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/DerivedCategory/IsZero.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
