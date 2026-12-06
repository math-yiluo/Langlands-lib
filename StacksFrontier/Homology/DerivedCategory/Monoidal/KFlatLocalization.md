# The symmetric monoidal derived category from K-flat complexes

Module `StacksFrontier.Homology.DerivedCategory.Monoidal.KFlatLocalization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be an abelian monoidal category whose tensor product is additive in each variable and preserves initial objects in each variable, with the graded-object tensor hypotheses that make `CochainComplex A ℤ` monoidal under the total tensor product. Tensor preserves homotopy equivalences of cochain complexes (`tensorHomotopyEquiv`, `homotopyEquivalences_isMonoidal`). Thus the total tensor descends to a monoidal structure `homotopyMonoidal` on the homotopy category, with braiding `homotopyBraided` and symmetry `homotopySymmetric` when these are supplied on complexes; `homotopyMu` compares the two tensor products.

The K-flat complexes contain the unit and are stable under tensor (`kFlat_tensorUnit`, `kFlat_tensor`), and with a braiding on complexes a K-flat complex is K-flat in the first variable (`kFlatLeft_of_kFlat`). So the K-flat objects of the homotopy category form a monoidal subcategory, closed under isomorphism, and with a braiding the quasi-isomorphisms between them are preserved under whiskering on either side (`quasiIso_whiskerRight`, `quasiIso_whiskerLeft`, `kFlatQuasiIso_isMonoidal`). If each complex receives a quasi-isomorphism from a K-flat complex, its derived category is the localization of this K-flat subcategory. This gives the structures `derivedMonoidal` (assuming a braiding on complexes) and `derivedSymmetric` (assuming a symmetric structure on complexes), obtained by localization, so that no coherence diagram is checked. For K-flat `K` and `L`, `derivedTensorIso` identifies `Q K ⊗ Q L` with `Q (K ⊗ L)`, and `derivedUnitIso` identifies the unit with `Q` of the unit complex.

## References

Stacks Tags 0FPT and 0GWP.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/DerivedCategory/Monoidal/KFlatLocalization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
