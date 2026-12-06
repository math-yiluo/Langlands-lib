# The successor comparison for pulled-back Laurent pieces

Module `StacksFrontier.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of schemes `k : T′ → T` and an invertible module L on T, `climbIso` identifies `k^*(L⊗ⁿ⁺¹)` with `k^*(L⊗ⁿ) ⊗ k^*L` for every integer n, the powers being those of Tag 01CU. It pulls back the inverse of the successor isomorphism `succIso : L⊗ⁿ ⊗ L ≅ L⊗ⁿ⁺¹`, then applies the comparison `splitIso` of the pullback of a tensor product with the tensor product of the pullbacks (Tag 01CD). The lemma `tensorRight_map` identifies the morphism action of right sheaf tensoring with monoidal right whiskering, as a specialization of `bridge_tensorRight`. Right tensoring by L is an equivalence (`isEquivalenceTensorRight`), and `pullbackModule` is the pullback `k^*L`. The module docstring announces the comparison `k^*(L⊗ⁿ) ≅ (k^*L)⊗ⁿ` in every integral degree, its successor laws and its multiplicativity in every bidegree; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/LaurentPullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 65 declarations of the source file 7 are kept. The 58 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
