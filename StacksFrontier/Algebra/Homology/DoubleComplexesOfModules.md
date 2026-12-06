# Forgetting scalars in a product-total quasi-isomorphism

Module `StacksFrontier.Algebra.Homology.DoubleComplexesOfModules`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a ring, K a double complex of R-modules with indices ℕ and ℤ, and ε : M → K⁰ a map of inner complexes killed by the first outer differential. `forget₂AddCommGrpCatAugmentIso` identifies forgetting scalars in the augmentation with augmenting after forgetting. If the augmented outer complex and all its outer complexes of inner opcycles are acyclic, those hypotheses pass to abelian groups by exactness and compatibility with opcycles (`acyclic_augment_forget₂`, `acyclic_opcycles_augment_forget₂`). `quasiIso_toProductTotal_forget₂` then applies Stacks 09J0 for abelian groups: the canonical map from the underlying M to the product total complex in abelian groups is a quasi-isomorphism.

`quasiIso_of_isProductTotal` applies this to a specified R-linear map M → T whose underlying map agrees with that canonical map under an isomorphism of the underlying T with the product total complex. Forgetting scalars detects quasi-isomorphisms. The module-valued complex T and its comparison are inputs.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DoubleComplexesOfModules.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
