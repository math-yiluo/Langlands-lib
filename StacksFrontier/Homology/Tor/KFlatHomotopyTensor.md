# K-flat localization and the homotopy tensor

Module `StacksFrontier.Homology.Tor.KFlatHomotopyTensor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring `R` and ℤ-indexed cochain complexes of `R`-modules in the universe of `R`, the file studies the K-flat part of the homotopy category `KC R` and constructs the tensor bifunctor on `KC R`.

- `KFlatObjects` is the property that the underlying complex is K-flat (`CochainComplex.StacksKFlat`); `kFlat_iff_acyclicTensorPreimage` rewrites it as acyclicity of the tensor with every acyclic complex, and `kFlat_unit` shows the tensor unit is K-flat. `kFlatObjects_isTriangulated` makes its full subcategory triangulated.
- `kFlatLocalizer` is the inclusion, as a localizer morphism from the quasi-isomorphisms between K-flat objects (`KFlatQuasiIso`) to all quasi-isomorphisms. `kFlatLocalizer_hasLeftResolutions` gives a K-flat resolution of each object, and `kFlatLocalizer_isLocalizedEquivalence` shows the inclusion induces an equivalence after localization.
- `tensorHomotopyEquiv`: the tensor product of two homotopy equivalences is a homotopy equivalence, so the tensor product of complexes descends (`tensor_inverts_homotopyEquivalences₂`) to `homotopyTensor` on all of `KC R`. `homotopyTensorComparison` identifies it on images of complexes with the image of their tensor product, `homotopyTensorLifting` records the descent in both variables, and `homotopyTensorRightIso` identifies tensoring on the right with the image of `K` with `Tright K`. Given a symmetric structure on complexes, `homotopyTensorBraiding` descends the braiding and `homotopyTensorBraiding_app` computes its components.
- `homotopyTensor_right_preserves_quasiIso`: tensoring on the right by a K-flat object preserves quasi-isomorphisms.

Triangulated closure follows by testing acyclicity after tensoring with each acyclic complex. The localization equivalence uses K-flat resolutions and the saturation and compatibility with the triangulation of the quasi-isomorphisms. The statements concern the homotopy category and localizers; no model of the derived category is chosen.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Tor/KFlatHomotopyTensor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
