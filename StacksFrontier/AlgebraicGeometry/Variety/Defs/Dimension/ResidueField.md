# Residue-field extensions and dimension over a field

Module `StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ResidueField`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X → Spec k` be over a field. The induced k-algebra structure of `κ(x)` factors through the residue field at the image (`AlgebraicGeometry.residueField_isScalarTower`), by naturality of evaluation. `spec_residueField_essFiniteType` gives essential finite type for the base residue field over k, without a finite-type hypothesis on f. If f is locally of finite type, `κ(x)/k` is finitely generated as a field extension (`residueField_essFiniteType`) and has finite transcendence degree (`residueField_finTrdeg`), using the tower with the base residue field.

If `i : Y → X` is surjective on stalks, the induced residue-field map at y is a k-algebra isomorphism, so the transcendence degrees at y and `i(y)` agree (`trdeg_residueField_of_surjectiveOnStalks`). This comparison does not assume finite type. On an affine open the stalk is the prime localization; its Krull dimension is the height of the corresponding prime (`AlgebraicGeometry.IsAffineOpen.ringKrullDim_stalk_eq_height`).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Defs/Dimension/ResidueField.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
