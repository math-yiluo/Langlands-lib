# Adic completion from an intertwined filtration

Module `StacksFrontier.RingTheory.AdicCompletion.IntertwinedFiltration`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be commutative, M an A-module, I an ideal and `K_n` a descending filtration of submodules. Suppose `I^nM ⊆ K_n` for all n and `K_{n+c} ⊆ I^nM` for a fixed c. Then `adicCompletionEquiv` identifies `lim← (M/K_n)` with the I-adic completion of M. The two maps use the quotient maps in each direction, with the index shifted by c in one direction. Their composites are transition maps, hence identities on compatible families.

For compatible maps `π_n : M → P_n` to a tower with transitions `T_{n,k} : P_k → P_n`, `towerComparison_bijective` identifies the compatible families in `M/ker π_n` with those in `P_n` if `im T_{n,k} = im π_n` whenever `k ≥ n + c`. Each stage quotient embeds, and any compatible family in the target has components in these images by reading c steps farther along the tower. Applying the two results to `K_n = ker π_n` gives `adicCompletionEquivTowerLimit` under both containment conditions and the image hypothesis.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/AdicCompletion/IntertwinedFiltration.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
