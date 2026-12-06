# The stalk of a sheaf kernel

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.KernelStalk`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism P : A ⟶ B of module sheaves on a ringed space X (`RingedSpace.{u, u}`, modules in the same universe) and x ∈ X, `Stacks.SheafOfModules.TensorStalkRingedSpace.injective_stalkMapL_kernel_ι` says the stalk map (ker P)_x → A_x is injective. Its image is ker(P_x) by `range_stalkMapL_kernel_ι`. Monomorphisms are stalkwise injective, and stalkwise exactness applied to ker P ⟶ A ⟶ B identifies the image with the kernel. The two stalk constructions used in these proofs have the same underlying additive map; the statements are over the stalk ring 𝒪_{X,x}.

If the images in A_x of a family of elements of (ker P)_x span ker(P_x), then the family spans (ker P)_x (`span_eq_top_of_span_image_eq_ker`): the stalk inclusion carries the span onto its full image and is injective. The module docstring announces a separate linear equivalence that is not defined here.

Reference: [Stacks Project, Tag 01AG](https://stacks.math.columbia.edu/tag/01AG).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/KernelStalk.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 3 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.TensorStalkRingedSpace.coe_kernelStalkLinearEquiv_apply`, `Stacks.SheafOfModules.TensorStalkRingedSpace.kernelStalkLinearEquiv`, `Stacks.SheafOfModules.TensorStalkRingedSpace.subtype_comp_kernelStalkLinearEquiv`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
