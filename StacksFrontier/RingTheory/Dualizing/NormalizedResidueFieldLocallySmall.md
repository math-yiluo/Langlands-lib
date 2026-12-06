# Residue-field normalization in a locally small derived category

Module `StacksFrontier.RingTheory.Dualizing.NormalizedResidueFieldLocallySmall`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a commutative Noetherian Cohen–Macaulay local ring of dimension `d` and residue field `k`. Assume the single-term complex with `ω` in some degree `n` is dualizing. `nonempty_derivedHom_residueField_iso_single_of_cohenMacaulay` identifies the coinduction of the single-term complex with `ω` in degree `-d` with `k` in degree zero. It applies normalization in the standard derived category and transports the isomorphism for `RHom_A(k,-)` to the locally small model. No assumption `n=-d` is needed. See [Stacks 079Q](https://stacks.math.columbia.edu/tag/079Q) and [0A7M](https://stacks.math.columbia.edu/tag/0A7M).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/NormalizedResidueFieldLocallySmall.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
