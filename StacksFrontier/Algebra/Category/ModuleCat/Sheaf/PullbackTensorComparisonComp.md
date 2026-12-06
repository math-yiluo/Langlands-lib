# Tensor and unit comparisons for composite pullback

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensorComparisonComp`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For morphisms `f : X → Y` and `g : Y → Z` of ringed spaces, `Stacks.PullbackTensorCoherence.pullbackCompIso` is the natural isomorphism `α : f^*g^* ≅ (g ∘ f)^*` on sheaves of modules. By `pullbackCompIso_app_inv_pullbackUnit`, the inverse of α sends the unit image of a local section for the composite pullback to its iterated unit image under g and then f.

For `A, B` sheaves of `𝒪_Z`-modules, write `c_(h, A, B) : h^*(A ⊗ B) → h^*A ⊗ h^*B` for the tensor comparison and `u_h : h^*𝒪_(target(h)) → 𝒪_(source(h))` for the unit comparison. The two identities are
`c_(g ∘ f,A,B) ∘ α_(A ⊗ B) = (α_A ⊗ α_B) ∘ c_(f,g^*A,g^*B) ∘ f^*(c_(g,A,B)),`
`u_(g ∘ f) ∘ α_(𝒪_Z) = u_f ∘ f^*(u_g).`
For `pullbackTensorComparison_comp`, `tensorSheaf_map_eq_tensorHom` identifies the bifunctor map on a pair of morphisms with their monoidal tensor, reducing it to a known composition formula. For `pullbackUnitComparison_comp`, extensionality on pullback-unit images reduces the claim to the composition of the structure sheaf maps on local sections. The monoidality of α announced in the module docstring is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackTensorComparisonComp.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.PullbackTensorCoherence.isMonoidal_pullbackCompIso_hom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
