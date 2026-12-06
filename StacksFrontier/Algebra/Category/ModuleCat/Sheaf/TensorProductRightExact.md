# Colimits and zero morphisms for tensor products of module sheaves

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorProductRightExact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let O be a sheaf of commutative rings on a site. The functors `Stacks.SheafOfModules.TensorLocalProperties.tensorSheafRight` and `tensorSheafLeft` are F ⊗ − and − ⊗ G, respectively, for the sheaf tensor product `Stacks.SheafOfModules.Tensor.sheafTensor`. Two instances, `isLocallyInjective_associatedRingMap_id` and `isLocallySurjective_associatedRingMap_id`, say that the identity of O, read as a map to the sheaf of rings underlying O, is locally injective and locally surjective.

If the fixed sheaf is presented as the sheafification of a presheaf P, `sheafifyTensorRightIso` and `sheafifyTensorLeftIso` identify these functors after precomposition with sheafification with tensoring objectwise by P followed by sheafification. The proof uses the comparison for sheafification of a tensor product, natural in both factors. For any sheaf, `counitIsoOfSheaf` presents it as the sheafification of its underlying presheaf.

`preservesColimits_tensorSheafRight` gives colimit preservation in the second variable (hence right exactness) for diagrams of size `(w,w)`; it is `Stacks.SheafOfModules.TensorColimits.tensorLeft_preservesColimits` applied in one universe. Both tensor functors on presheaves preserve zero maps by colimit preservation (`preservesZeroMorphisms_tensorLeft`, `preservesZeroMorphisms_tensorRight`), and the corresponding functors on sheaves do too (`preservesZeroMorphisms_tensorSheafRight`, `preservesZeroMorphisms_tensorSheafLeft`). The proof passes through the comparison isomorphisms and `CategoryTheory.Limits.preservesZeroMorphisms_of_isIso_counit`: if the counit of a left adjoint L is invertible and both L and L followed by a functor preserve zero maps, so does that functor.

The rings and modules share universe `w`. The file assumes that forgetting commutativity preserves sheaves that weak sheafification of abelian groups exists, and that its weak equivalences are the locally bijective maps. The module docstring also announces a first-variable colimit instance and results on global presentations; those are not stated here.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 4.1.5 | `tensorSheafRight` | partial |
| EGA | 0 4.1.5 | `tensorSheafLeft` | partial |
| EGA | 0 4.1.5 | `preservesColimits_tensorSheafRight` | partial, tensor product |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorProductRightExact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 13 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.TensorLocalProperties.exists_isColimitCofan_tensorSheaf`, `Stacks.SheafOfModules.TensorLocalProperties.exists_presentation_tensorSheaf`, `Stacks.SheafOfModules.TensorLocalProperties.freeModel_isFree`, `Stacks.SheafOfModules.TensorLocalProperties.isLeftAdjoint_moduleSheafification`, `Stacks.SheafOfModules.TensorLocalProperties.preservesColimit_parallelPair_tensorSheafLeft`, `Stacks.SheafOfModules.TensorLocalProperties.preservesColimit_parallelPair_tensorSheafRight`, `Stacks.SheafOfModules.TensorLocalProperties.preservesColimits_tensorSheafLeft`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
