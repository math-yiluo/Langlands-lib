# Vanishing on quasi-coherent ideals forces a unit ideal from a basic-open cover

Module `StacksFrontier.AlgebraicGeometry.SerreAffinenessCriterion.UnitIdealFromCover`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be a scheme with `H¹(X, 𝓘) = 0` for every quasi-coherent subobject `𝓘` of `𝒪_X` (the hypothesis `hH₁`, stated with `Hgroup`). `isZero_hgroup_one_subobject_biprod` extends this to quasi-coherent subobjects of `M ⊞ 𝒪_X`, for a quasi-coherent `M` whose quasi-coherent subobjects already have vanishing `H¹`: the image of the projection to `𝒪_X` is a quasi-coherent ideal, its kernel embeds in `M` (`mono_arrow_comp_fst`), and the long exact sequence handles the middle term. With the splittings `freeFinOneIso` and `freeFinSuccIso` of finite free sheaves, `isZero_hgroup_one_subobject_free` inducts to quasi-coherent subobjects of the free sheaf on `n + 1` letters.

For a finite family `f i ∈ Γ(X, 𝒪_X)` whose basic opens `X_{f i}` cover `X`, `epi_freeHomEquiv_symm_sectionOfTop` makes the corresponding map `𝒪_X^{⊕I} → 𝒪_X` an epimorphism: over `X_{f i}` the section `f i` is a unit. With `I` also nonempty, `span_eq_top_of_forall_mem_basicOpen` applies the vanishing to the quasi-coherent kernel to lift `1` to a global section of the free sheaf, which writes `1 = ∑ bᵢ f i`; so the `f i` generate the unit ideal. No affineness of the basic opens is needed.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SerreAffinenessCriterion/UnitIdealFromCover.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
