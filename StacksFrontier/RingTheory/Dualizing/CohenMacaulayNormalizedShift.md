# The normalizing degree of a dualizing module

Module `StacksFrontier.RingTheory.Dualizing.CohenMacaulayNormalizedShift`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a Cohen–Macaulay Noetherian local ring and `ω` an `A`-module in the universe of `A` such that `ω` placed in some degree `n` is a dualizing complex. `isNormalizedDualizingComplex_single_neg_localRingDimension` proves that `ω` placed in degree `−dim A` is a normalized dualizing complex. Some shift `K⟦−m⟧` of the dualizing complex is normalized, and shifting a module in degree `n` by `−m` places it in degree `n + m`. The Cohen–Macaulay case of Tag 0AWS identifies a normalized dualizing complex with a module in degree `−dim A`, which forces `n + m = −dim A` when `ω` is nonzero; when `ω` is zero both complexes are zero and hence isomorphic, and normalization transports along the isomorphism.

The module docstring also lists the vanishing of `Ext^i_A(κ, ω)` for `i ≠ dim A`; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/CohenMacaulayNormalizedShift.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `Dualizing.subsingleton_ext_residueField_single_of_ne_localRingDimension`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
