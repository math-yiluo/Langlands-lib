# Generation of a stalk from a cyclic module of affine sections

Module `StacksFrontier.AlgebraicGeometry.PicSurjectiveOpen.AffineGenerator`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let M be quasi-coherent, `A ⊆ X` affine, and `t ∈ M(A)`. If `r ↦ rt` from `𝒪_X(A)` to `M(A)` is surjective, then `t_y` generates `M_y` for each `y ∈ A` (`Stacks.PicSurjectiveOpen.exists_smul_germ_eq_of_surjective_smul`). The stalk is the localization of `M(A)` at the prime corresponding to y. Clear the denominator of a stalk element, write its numerator as rt, and invert the denominator in the local ring. The map on sections need not be injective and M need not be invertible. The module docstring announces that, when `r ↦ rt` is bijective, `t` generates `M` over every open inside `A`, and that its germs avoid `𝔪_y M_y`; neither result is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PicSurjectiveOpen/AffineGenerator.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.PicSurjectiveOpen.generatorSectionsOfBijectiveSmul`, `Stacks.PicSurjectiveOpen.notMem_maximalIdeal_smul_top_germ_of_bijective_smul`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
