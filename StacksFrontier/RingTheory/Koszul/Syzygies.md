# Koszul syzygies for a family generating the unit ideal

Module `StacksFrontier.RingTheory.Koszul.Syzygies`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a commutative ring and a : I → R a family, with I an arbitrary index type. The Koszul syzygies of a are the elements a_j·e_i − a_i·e_j of `I →₀ R`, where e_i is `Finsupp.single i 1`.

- `Koszul.span_koszul_le_ker_linearCombination`: the Koszul syzygies span a submodule of the kernel of `Finsupp.linearCombination R a`, x ↦ ∑ x_i·a_i (no hypothesis on a).
- `Koszul.mem_span_koszul_of_linearCombination_eq_zero` and `Koszul.span_koszul_eq_ker_linearCombination`: if the a_i span R, every relation x is in the span of the Koszul syzygies, so the span equals the kernel.
- `Koszul.span_koszul_tmul_eq_ker_map_id`: let A be free with basis b indexed by ι, M free of rank one (an equivalence e : M ≃ R), π : A → M linear with π(b_i) = s_i, and the family s spanning M. Then the kernel of `TensorProduct.map π id : A ⊗ M → M ⊗ M` is spanned by the elements b_i ⊗ s_j − b_j ⊗ s_i.

For the second result, write 1 = ∑ c_k·a_k; for each k, a_k·x is a combination of syzygies because ∑ x_j·a_j = 0, and x = ∑ c_k·(a_k·x). The third result transports the second along A ⊗ M ≃ (ι →₀ R) and M ⊗ M ≃ R induced by b and e; a private lemma shows that s spans M exactly when the scalars e(s_i) span R.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Koszul/Syzygies.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
