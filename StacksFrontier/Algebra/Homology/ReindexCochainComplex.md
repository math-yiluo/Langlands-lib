# Sign-free translation of a cochain complex

Module `StacksFrontier.Algebra.Homology.ReindexCochainComplex`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an integer-indexed cochain complex `F` and an integer `k`, `CochainComplex.reindexBy F k` translates degrees: its degree-`n` term is `F^(k+n)` and its differential from `n` to `m` is the original differential from `k+n` to `k+m`, with no sign. This definition only needs a category with zero morphisms.

In a preadditive category, `reindexByIsoShift` is an isomorphism to the usual shift `F⟦k⟧`, whose differential has sign `(-1)^k`. Both the forward and inverse components are the relevant degree identification multiplied by `(-1)^(kn)`. The signs on adjacent degrees differ by the factor in the shifted differential, and each sign squares to one.

The file also proves the sign identity `(-1)^(kq) · (-1)^(pk) = (-1)^(k(p+q))` for integers `k, p, q` (`negOnePow_shift_summand_cancel`).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/ReindexCochainComplex.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
