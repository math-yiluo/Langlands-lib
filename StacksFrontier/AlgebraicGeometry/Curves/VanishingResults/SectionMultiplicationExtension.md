# The exact sequence of multiplication by a section

Module `StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.SectionMultiplicationExtension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In Situation Tag 0B5D, let `ℒ` be invertible, let `ω` and `ω ⊗ ℒ` be coherent, and assume `ω` has no nonzero coherent submodule supported in dimension at most zero. For a global section `s` of `ℒ` vanishing at a closed point `x` and at no generic point of an irreducible component other than `x`, `exists_shortExact_sectionMul` gives a short exact sequence `0 → ω → ω ⊗ ℒ → 𝒬 → 0` whose first map is multiplication by `s`, with `𝒬` coherent, quasi-coherent and supported in dimension at most zero, and with the image of `ω_x` inside `𝔪_x (ω ⊗ ℒ)_x`.

`sectionMulHom ω L s` is multiplication by `s`, built in the monoidal spelling of the tensor product and carried to the sheafified tensor product by a comparison isomorphism. `bijective_mapFun_sectionMulHom` makes it bijective on stalks at points of the nonvanishing locus (clause 2 of Tag 01CY), and `mem_maximalSmul_mapFun_sectionMulHom` and `range_modulesStalkFunctor_map_sectionMulHom_le` put its stalk image in `𝔪_x (ω ⊗ ℒ)_x` where `s` vanishes.

For supports, `modulesStalkFunctor_map_apply` identifies two spellings of the stalk map, `notMem_supp_of_subsingleton_modulesStalk` excludes points with zero stalk, and `notMem_supp_cokernel_of_surjective_mapFun` and `notMem_supp_kernel_of_injective_mapFun` exclude points where the stalk map is surjective, respectively injective. `isCoherent_kernel_of_isCoherent` and `isCoherent_cokernel_of_isCoherent`, through their `_aux` forms over a general sheaf of rings, give coherence of kernels and cokernels of maps between coherent modules (Tag 01BY (3)). `notMem_genericPointsOne_of_isClosed_singleton` says a closed point is not the generic point of a one-dimensional component, so by `mem_nonvanishingLocus_of_mem_genericPointsOne` the section `s` is nonvanishing at every such generic point.

In the main theorem, the kernel and cokernel of multiplication by `s` are coherent and unsupported at those generic points, so their supports have dimension at most zero; the hypothesis on `ω` then makes the kernel zero.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Curves/VanishingResults/SectionMultiplicationExtension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
