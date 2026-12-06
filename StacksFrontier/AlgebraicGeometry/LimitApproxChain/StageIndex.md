# Indexing ring stages by distinguished subalgebras

Module `StacksFrontier.AlgebraicGeometry.LimitApproxChain.StageIndex`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a diagram of commutative rings F : K ⥤ CommRingCat over a preorder K and a predicate P on the ℤ-subalgebras of each ring F.obj k, `StageSubalgebra F P` is the type of pairs (k, A) with A a ℤ-subalgebra of F.obj k satisfying P. `transport` sends a subalgebra to its image under the transition map along k ≤ k'; `transport_rfl`, `transport_transport` and `transport_mono` give its identity, composition and monotonicity laws. The instance `instPreorder` orders pairs by (k, A) ≤ (k', A') when k ≤ k' and the transport of A lies in A'.

The monotone projection `proj` sends a pair to its stage (`proj_apply`). When every stage carries a distinguished subalgebra, `exists_le_proj` shows that its image is cofinal, and `nonempty` that the pairs form a nonempty type when K is nonempty. `isDirected` shows that the pairs are directed when K is directed, the distinguished subalgebras are finitely generated, and every finitely generated subalgebra lies in a distinguished one: move the two subalgebras to a common later stage and take a distinguished subalgebra containing the join of their images.

The specializations to the finite-type open models of Tag 01Z7, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitApproxChain/StageIndex.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 11 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.StageSubalgebra.isDirected_isFiniteTypeOpenModel`, `Stacks.StageSubalgebra.le_iff`, `Stacks.StageSubalgebra.nonempty_isFiniteTypeOpenModel`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
