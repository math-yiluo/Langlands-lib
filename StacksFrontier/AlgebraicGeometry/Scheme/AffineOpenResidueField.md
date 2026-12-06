# Residue fields on affine opens

Module `StacksFrontier.AlgebraicGeometry.Scheme.AffineOpenResidueField`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For x in an affine open U, `residueFieldEquivOfAffineOpen` identifies the scheme residue field at x with the residue field of the prime of Γ(X,U) corresponding to x. The stalk at x and the localization of Γ(X,U) at that prime are both localizations at the prime complement. The comparison isomorphism between them induces the residue-field isomorphism.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Scheme/AffineOpenResidueField.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
