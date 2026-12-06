# Multiplication of twists on projective spectra

Module `StacksFrontier.AlgebraicGeometry.TwistTensor.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `𝒮` be a graded ring, p ∈ `𝒮 (e + d)` and q ∈ `𝒮 e`. On D₊(pq) the powers of the ratio p/q trivialize the twists 𝒪(nd).

- `isIso_twistMultiplicationMap_over_basicOpen_mul`: for a = nd and b = md, the multiplication map 𝒪(a) ⊗ 𝒪(b) → 𝒪(a+b) (`twistMultiplicationMap`) becomes an isomorphism on the restricted site of D₊(pq).
- `ratioLocus_le_whereInvertible`: the ratio locus for k, the union of the D₊(fg) with deg f = deg g + k, is contained in the locus W_k of Tag 01MU.
- `isIso_twistMultiplicationMap_of_ratioLocus_eq_top`: if the ratio locus for k is all of Proj (hypothesis `hk`), then 𝒪(kn) ⊗ 𝒪(km) → 𝒪(kn + km) is an isomorphism of sheaves of modules, for all integers n, m.

The pure tensor formula `twistMultiplicationMap_tmul` computes the multiplication pointwise. On every open inside D₊(pq) the three twists are free of rank one with generators powers of p/q, and the tensor of the two generators goes to the generator of the target (`ratioFun_mul`), so by `bijective_of_tmul_generators` the sheafification unit followed by the multiplication is bijective on sections. The unit is an isomorphism on stalks, so the multiplication is an isomorphism on stalks at every point of D₊(pq) (`isIso_stalkFunctor_map_twistMultiplication`), hence bijective on sections there; the global form is checked on stalks. The module docstring also lists a statement that D₊(pq) is a good open for d; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TwistTensor/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 15 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.TwistTensor.isGoodOpen_basicOpen_mul`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
