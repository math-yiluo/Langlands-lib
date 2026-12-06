# Nakayama’s lemma for a local ring

Module `StacksFrontier.RingTheory.Depth.Nakayama`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

This file states Nakayama’s lemma for the maximal ideal of a local ring.

`Module.maximalIdeal_smul_top_ne_top` says that 𝔪M ≠ M for a nonzero finite module over a commutative local ring with maximal ideal 𝔪. It applies Nakayama’s lemma using the Jacobson radical of the annihilator.

For any finite module over a commutative ring, `Module.one_le_depth_iff_exists_isSMulRegular` gives depth at least one along I exactly when some element of I acts injectively. If IM ≠ M, a regular list of positive length supplies such an element and conversely a singleton list works. If IM = M, the determinant form of Nakayama gives an element of I that acts as the identity.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Depth/Nakayama.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
