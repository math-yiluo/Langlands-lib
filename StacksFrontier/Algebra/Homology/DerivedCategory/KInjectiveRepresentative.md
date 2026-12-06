# K-injective representatives and the value of a right derived functor

Module `StacksFrontier.Algebra.Homology.DerivedCategory.KInjectiveRepresentative`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an abelian category C : Type (u+1) with morphisms in Type u and a chosen derived category with morphisms in Type (u+1), assume that every integer cochain complex admits a quasi-isomorphism into a K-injective complex. Then `exists_isKInjective_representative` represents each derived object by a K-injective complex up to isomorphism, by resolving a preimage under localization. If F : C ⥤ A is additive, with A another such category, and RF is right derived from its action on the homotopy category followed by localization, `rightDerivedObjIso` identifies RF(QI) with Q(FI) for K-injective I. This is the unit evaluated on I, transported to the complex model. Resolution existence is supplied, not derived from the ambient category.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/KInjectiveRepresentative.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
