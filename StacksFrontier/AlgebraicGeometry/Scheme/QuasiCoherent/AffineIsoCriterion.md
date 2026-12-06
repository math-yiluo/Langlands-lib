# Detecting an isomorphism on affine global sections

Module `StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.AffineIsoCriterion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism φ : M ⟶ N between quasi-coherent sheaves of modules on a scheme X with `IsAffine X`, `Stacks.AlgebraicGeometry.AffineBaseChange.isIso_of_isIso_app_top` says that if `φ.app ⊤` is an isomorphism on global sections, then φ is an isomorphism of sheaves. The proof restricts along the isomorphism Spec Γ(X, ⊤) ⟶ X, applies the library's criterion `isIso_of_isIso_moduleSpecΓ` for a literal spectrum, proved in another file, and reflects the isomorphism back, since restriction along an isomorphism is full and faithful.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Scheme/QuasiCoherent/AffineIsoCriterion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
