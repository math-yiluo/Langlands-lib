# Multiplicative comparison of integer tensor powers

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPowerMapMultiplication`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a functor between module-sheaf categories over commutative ring sheaves, on sites with weak sheafification of abelian groups and locally bijective weak equivalences. Suppose L and R(L) are invertible and that isomorphisms R(M ⊗ N) ≅ R(M) ⊗ R(N) and R(𝟙) ≅ 𝟙 are supplied. The map `tensorPowerComparison` gives R(Lⁿ) ≅ R(L)ⁿ in each integer degree, using the tensor comparison with second factor L and the unit comparison; it commutes with the successor isomorphisms and with reindexing (`map_tensorPowerSuccIso_tensorPowerComparison`, `tensorPowerComparison_reindex`).

Transport of the coherent multiplication of powers through these maps defines `mulIsoOfComparison`, characterized by `mulIsoOfComparison_spec`. The compatibilities of the tensor comparison are the predicates `IsNaturalLeft`, `IsNaturalRight`, `IsAssociative`, `IsLeftUnital`, `IsRightUnital` and `IsSymmetric`. Under the relevant ones, the transported multiplication satisfies the zero- and one-degree normalizations, associativity, and commutativity (`mulIsoOfComparison_zero_left`, `mulIsoOfComparison_zero_right`, `mulIsoOfComparison_one_right`, `mulIsoOfComparison_assoc`, `mulIsoOfComparison_comm`). The proofs cancel the comparison isomorphisms and reduce the resulting equalities to the laws of the coherent multiplication of L, restated for the tensor product sheaf as `coherentMulIso_zero_left_tensorSheaf` and its companions, and to the stipulated compatibilities, using general rewriting lemmas in a monoidal category such as `whiskerLeft_rightUnitor_transfer`. Thus `tensorPowerCoherenceOfComparison` packages a coherent multiplication on the powers of R(L); its uniqueness gives `mulIsoOfComparison_eq` and the multiplicativity identity `map_coherentMulIso_tensorPowerComparison` in all integer degrees, including negative ones, under all six compatibilities.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorPowerMapMultiplication.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
