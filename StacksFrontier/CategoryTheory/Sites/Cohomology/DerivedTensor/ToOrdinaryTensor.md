# The canonical comparison from derived to ordinary tensor

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.ToOrdinaryTensor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be a ringed site whose morphisms, structure sheaf and modules share a universe, with the sheafification, additivity and totalization hypotheses on the sheaf tensor. Choose a K-flat resolution P → K for the first complex (`kFlatRes`, with augmentation `kFlatResMap`; `isKFlat_kFlatRes`, `quasiIso_kFlatResMap`). The derived tensor of this resolution map is invertible. Compare the derived tensor of P with L to their ordinary tensor complex, then apply the map from that tensor complex to the one for K and L. Inverting the first derived map defines `toTensor`, the comparison from derived tensor to the ordinary total tensor complex in the derived category.

The main result, `toTensor_comp_of_kFlat`, is the defining property for an arbitrary map a : A ⟶ K out of a K-flat complex A: precomposed with the derived tensor of a, `toTensor` is the comparison at A followed by the ordinary total tensor of a. So the value does not depend on the chosen resolution. The proof completes A → K ← P to a square with a K-flat corner, by the right calculus of fractions for quasi-isomorphisms of the homotopy category and a further K-flat resolution, and uses that total tensor with a fixed complex factors through the homotopy category. From it follows `toTensor_naturality`, naturality in both complexes with no K-flatness hypothesis. By `isIso_toTensor_of_kFlat_left` and `isIso_toTensor_of_kFlat_right` the comparison is an isomorphism if either complex is K-flat: the only non-invertible step in its definition is the total tensor of the augmentation P → K with L, a quasi-isomorphism when L is K-flat, or when K is K-flat (a quasi-isomorphism between K-flat complexes). `kFlatComparison_naturality_left` and `kFlatComparison_naturality_right` are the naturality of the K-flat comparison in one variable.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/ToOrdinaryTensor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
