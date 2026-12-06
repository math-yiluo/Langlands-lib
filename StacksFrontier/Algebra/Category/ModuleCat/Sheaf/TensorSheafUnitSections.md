# Local sums of pure tensors in the tensor product sheaf

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorSheafUnitSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ringed space X whose carrier and rings lie in one universe, `Stacks.SheafOfModules.TensorUnit.isLocallySurjective_sheafifyUnit` says that the unit of sheafification of an `𝒪_X`-module presheaf is locally surjective on the site of opens, by the local surjectivity of the underlying sheafification unit. Thus for any `𝒪_X`-module sheaves `F, G`, open U, and `t ∈ (F⊗_(𝒪_X)G)(U)`, `exists_sieve_sum_toTensorSheafSection` gives a covering sieve on U on whose arrows `V → U` the restriction of t is a finite sum of images of tensors `a_j ⊗ b_j` with `a_j ∈ F(V)`, `b_j ∈ G(V)`. On the image sieve of the unit, lift each restriction to the sectionwise tensor product and use its expression as a finite sum of pure tensors. The decomposition need not exist on U itself or be compatible as a choice on the sieve. The module docstring also announces the unitors of the tensor product computed on sections and a sheafification lemma; they are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorSheafUnitSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 2 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.TensorUnit.presheaf_leftUnitor_app`, `Stacks.SheafOfModules.TensorUnit.presheaf_rightUnitor_app`, `Stacks.SheafOfModules.TensorUnit.sheafifyFunctor_map_sheafifyUnit`, `Stacks.SheafOfModules.TensorUnit.sheafifyMap_sheafifyValIso_sheafifyUnit`, `Stacks.SheafOfModules.TensorUnit.sheafifyValIso_hom_sheafifyUnit`, `Stacks.SheafOfModules.TensorUnit.tensorSheafUnitRightIso_hom_toTensorSheafSection`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
