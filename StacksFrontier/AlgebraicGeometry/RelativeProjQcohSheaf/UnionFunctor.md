# Successor identity for pullback of Laurent powers

Module `StacksFrontier.AlgebraicGeometry.RelativeProjQcohSheaf.UnionFunctor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `k : T′ → T` be a morphism of schemes and L an invertible module on T. For `n ∈ ℤ`, `laurentPullback_succIso` identifies two maps from `k^*(L⊗ⁿ ⊗ L)` to `(k^*L)⊗ⁿ⁺¹` (powers of Tag 01CU). One pulls back the source successor isomorphism and then compares degree `n + 1`; the other uses the tensor comparison of `k^*` (Tag 01CD), applies the degree-n comparison tensored with `k^*L`, and then uses the target successor isomorphism.

The proof applies compatibility of tensor-power comparison with the successor isomorphism and identifies tensoring the degree-n comparison with the identity of `k^*L` as right whiskering (`tensorRight_map`). The equation includes negative n. The module docstring announces the functors `F` and `F_d` of the display 01NX with their functor laws, and the comparison and coherence results they rest on; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/UnionFunctor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 25 declarations of the source file 1 are kept. The 24 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 3 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
