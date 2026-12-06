# Residue field isomorphisms after base change

Module `StacksFrontier.AlgebraicGeometry.Scheme.ResidueFieldMapPullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

An isomorphism on residue fields at a given point is preserved at every point above it after base change.

For maps `f : X ⟶ Y` and `g : Y' ⟶ Y` and a point `z` of their pullback, `pullback_snd_residueFieldMap_isIso` assumes `hfx`, that `f` induces an isomorphism on residue fields at the first projection of `z`. It proves that the second projection induces an isomorphism on residue fields at `z`.

The proof uses the spectrum of the tensor product of the residue fields describing the pullback point. The hypothesis identifies the tensor product with the residue field of the second projection. Its spectrum therefore maps to `Y'` through the canonical residue-field point. The map from the tensor-product spectrum to the pullback also induces an isomorphism at the point representing `z`, so it can be cancelled in the residue-field comparison.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Scheme/ResidueFieldMapPullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
