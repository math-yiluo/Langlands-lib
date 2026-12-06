# Epimorphisms and regularity in abelian categories

Module `StacksCore.CategoryTheory.Abelian.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In an abelian category, `CategoryTheory.Abelian.isoCokernelKernel` identifies the target of an epimorphism `f : X ⟶ Y` with the cokernel of its kernel inclusion. It is the uniqueness of cokernels, an epimorphism being a cokernel of its kernel. The lemma `CategoryTheory.Abelian.comp_inv_factorThruCoimage` identifies the canonical coimage projection with `f ≫ inv (Abelian.factorThruCoimage f)`; the proof cancels the coimage-to-target isomorphism.

The instance `CategoryTheory.Abelian.abelianRegular` makes every abelian category regular. Kernel pairs have coequalizers, and pullbacks of regular epimorphisms are regular epimorphisms because epimorphisms are stable under pullback and every epimorphism is regular. The first two declarations require `f` to be epi. A section docstring also announces the comparison of a monomorphism with the kernel of its cokernel and the pullback of a monomorphism as a kernel; neither is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0109](https://stacks.math.columbia.edu/tag/0109) | `CategoryTheory.Abelian` |  |
| [010D](https://stacks.math.columbia.edu/tag/010D) | `CategoryTheory.Abelian.hasFiniteLimits` |  |
| [010D](https://stacks.math.columbia.edu/tag/010D) | `CategoryTheory.Abelian.hasFiniteColimits` |  |
| [05PJ](https://stacks.math.columbia.edu/tag/05PJ) | `CategoryTheory.Abelian.PullbackToBiproductIsKernel.isLimitPullbackToBiproduct` |  |
| [05PJ](https://stacks.math.columbia.edu/tag/05PJ) | `CategoryTheory.Abelian.BiproductToPushoutIsCokernel.isColimitBiproductToPushout` |  |
| [05PK](https://stacks.math.columbia.edu/tag/05PK) | `CategoryTheory.Abelian.epi_pullback_of_epi_f` |  |
| [05PK](https://stacks.math.columbia.edu/tag/05PK) | `CategoryTheory.Abelian.mono_pushout_of_mono_g` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksCore/CategoryTheory/Abelian/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 3 are kept. The 10 left out are not needed by the results for which the extract is made: `CategoryTheory.Abelian.comp_isoCokernelKernel_hom`, `CategoryTheory.Abelian.comp_isoCokernelKernel_inv`, `CategoryTheory.Abelian.inv_factorThruImage_comp`, `CategoryTheory.Abelian.isLimitKernelForkOfIsPullback`, `CategoryTheory.Abelian.isoKernelCokernel`, `CategoryTheory.Abelian.isoKernelCokernel_hom_comp`, `CategoryTheory.Abelian.isoKernelCokernel_inv_comp`, `CategoryTheory.Abelian.isoKernelOfIsPullback`, `CategoryTheory.Abelian.isoKernelOfIsPullback_hom_comp`, `CategoryTheory.Abelian.isoKernelOfIsPullback_inv_comp`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
