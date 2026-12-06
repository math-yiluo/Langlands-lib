# The normalized dualizing shift of a regular local ring

Module `StacksFrontier.RingTheory.Dualizing.RegularLocalNormalizedShift`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Write `A[0]` for a commutative ring `A` placed in degree zero in its derived category.

- `Dualizing.nontrivial_ext_single_self_shift`: for a nonzero `A` and any `n : ℤ`, the group `Ext^{-n}(A[0], A[0]⟦n⟧)` is nontrivial, since the shift isomorphism `(A[0]⟦n⟧)⟦-n⟧ ≅ A[0]` gives a nonzero element.
- `Dualizing.exists_ringKrullDim_eq_and_isNormalizedDualizingComplex_single_self_shift`: for a regular local ring `A` there is `d : ℕ` with `ringKrullDim A = d` and `A[0]⟦d⟧` a normalized dualizing complex.

Proof of the second: `A` is Gorenstein, so some shift `A[0]⟦k⟧` is normalized. The two halves of Stacks, Tag 0A7U applied to the module `A` compare `k` with the depth `δ` of `A`, which equals `dim A` for a regular local ring: the nonvanishing above in degree `-k` gives `0 ≤ k ≤ δ` from the degree bound, using `dim supp(A) = dim A = δ`, and `δ ≤ k` from the minimality of the depth. Hence `k = δ`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/RegularLocalNormalizedShift.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
