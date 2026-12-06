# Normalized dualizing complexes and residue-field tests

Module `StacksFrontier.RingTheory.Dualizing.Normalized`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative Noetherian local ring `A` with residue field `k`, `IsNormalizedDualizingComplex` means that `K` is dualizing and that coinduction `RHom_A(k,K)` is isomorphic to `k` in degree zero in `D(k)`.

`residueFieldMap_finite` proves that a finite local homomorphism induces a finite map of residue fields, by passing through the residue quotients. `exists_linearMap_retraction_of_finite_extension` splits a finite field extension linearly by restricting a field-linear left inverse of the inclusion along the scalar tower. For a field `k`, `residueSingle_id_ne_zero` proves the identity of the degree-zero object is nonzero by faithfulness of the single-object functor, and `residueSingle_shift_hom_eq_zero` says that all maps `k[0] → k[0][n]` vanish for `n ≠ 0`, using t-structure orthogonality for negative shifts and projective Ext vanishing for positive shifts.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/Normalized.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
