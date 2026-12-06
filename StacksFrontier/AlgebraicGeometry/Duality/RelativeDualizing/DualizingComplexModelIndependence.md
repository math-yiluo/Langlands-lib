# Invariance of dualizing complexes under change of model

Module `StacksFrontier.AlgebraicGeometry.Duality.RelativeDualizing.DualizingComplexModelIndependence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a locally Noetherian scheme, `Stacks.Duality.hasDualizingModelOn_modelEquiv_iff` states that carrying a dualizing model on an affine open U is invariant under the equivalence between two chosen models of D(𝒪_X). This equivalence commutes with exact restriction to U, so the same ring-theoretic complex serves as a witness. Quantifying over affine opens gives `Stacks.Duality.isDualizingComplex_modelEquiv_iff`. The equivalence also identifies the images of a module placed in degree n, giving `Stacks.Duality.isDualizingComplex_singleFunctor_model_iff`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/RelativeDualizing/DualizingComplexModelIndependence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
