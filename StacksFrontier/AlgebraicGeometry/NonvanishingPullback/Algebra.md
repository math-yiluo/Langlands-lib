# Detecting maximal-ideal multiples after base change

Module `StacksFrontier.AlgebraicGeometry.NonvanishingPullback.Algebra`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a local homomorphism of commutative local rings, membership in the maximal ideal times a module can be detected after extending scalars to the target ring.

`Stacks.NonvanishingPullback.mem_maximalIdeal_smul_iff_one_tmul` takes a local algebra map `A → B` and an arbitrary `A`-module `M` in the same universe. It equates `m ∈ 𝔪_A M` with `1 ⊗ m ∈ 𝔪_B(B ⊗_A M)`. The lemma `mem_ideal_smul_top_iff_of_linearEquiv` transports membership in the submodule of ideal multiples across a linear equivalence.

The proof reads each condition as vanishing after tensoring with the relevant residue field. Tensor base change identifies the resulting pure tensors, and faithful flatness of the residue-field extension reflects zero. Locality supplies that field extension.

This is the ring and module calculation for the nonvanishing pullback assertion of Tag 0H78. The geometric argument uses the stalk comparison of Tag 0098.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/NonvanishingPullback/Algebra.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
