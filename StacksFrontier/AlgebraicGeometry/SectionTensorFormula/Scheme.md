# Tensor products of sections on a scheme

Module `StacksFrontier.AlgebraicGeometry.SectionTensorFormula.Scheme`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `F G : X.Modules` on a scheme X and an open U, `tensorSectionLinear` is the `Γ(X, U)`-linear map `Γ(F, U) ⊗_{Γ(X, U)} Γ(G, U) → Γ(F ⊗ G, U)`: the comparison `toTensorSection` (the sheafification unit followed by the identification with the monoidal product) evaluated at U. The tensor section `tensorSection F G m n` is the image of the pure tensor `m ⊗ₜ n` (`tensorSectionLinear_tmul`). It is additive and `Γ(X, U)`-linear in each variable (`tensorSection_add_left`, `tensorSection_add_right`, `tensorSection_smul_left`, `tensorSection_smul_right`). By naturality of the comparison, restriction sends the tensor section to the tensor section of the restricted sections (`map_tensorSection`), so its germ at a point can be computed after restricting both factors to a smaller open containing the point (`germ_tensorSection`). The comparison is not asserted to be bijective on any open. The module docstring also mentions a scoped notation for `tensorSection` and the vanishing of products with a zero factor, which are not in the file.

## References

Stacks Project, Tag 01CA and Tag 05NA.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionTensorFormula/Scheme.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 10 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.SectionTensorFormula.tensorSection_eq`, `Stacks.SectionTensorFormula.tensorSection_zero_left`, `Stacks.SectionTensorFormula.tensorSection_zero_right`, `Stacks.SectionTensorFormula.«_aux_StacksFrontier_AlgebraicGeometry_SectionTensorFormula_Scheme___macroRules_Stacks_SectionTensorFormula_term_⊗ₛ__1»`, `Stacks.SectionTensorFormula.«term_⊗ₛ_»`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
