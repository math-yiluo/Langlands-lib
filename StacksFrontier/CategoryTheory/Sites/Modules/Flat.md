# Flatness of presheaves and sheaves of modules

Module `StacksFrontier.CategoryTheory.Sites.Modules.Flat`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In the namespace `AlgebraicGeometry.SheafOfModules.PresheafOfModules`, for a presheaf of commutative rings `O`, `tensorObj G F` is the objectwise tensor product of two presheaves of modules over the underlying presheaf of rings, with restriction maps `tensorMap` acting on pure tensors by restricting each factor (`tensorMap_tmul`). The two module universes and the ring universe are independent, and the output lies in the maximum of the module universes. `tensorRight F` tensors on the right with `F`, and the presheaf-level `IsFlat F` asks that `tensorRight F`, an endofunctor when the module universes agree, be exact in the sense of `exactFunctor`: it preserves finite limits and finite colimits.

For a sheaf of commutative rings `O` on a site with weak abelian sheafification whose inverted maps are the locally bijective ones, and on which composing with `forget₂ CommRingCat RingCat` preserves sheaves, `AlgebraicGeometry.SheafOfModules.IsFlat F` asks that tensoring on the right with `F` by `Stacks.SheafOfModules.Tensor.sheafTensor`, the sheafification of the objectwise tensor product, be exact. For a morphism `f : O ⟶ O'` of sheaves of commutative rings, `IsFlatMap f` asks that the unit module of `O'`, viewed as an `O`-module by restriction of scalars along `f`, be flat. The module docstring also lists a flatness of morphisms of presheaves of rings, which is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03ER](https://stacks.math.columbia.edu/tag/03ER) | `IsFlat` | part (1), for the objectwise tensor product AlgebraicGeometry.SheafOfModules.PresheafOfModules.tensorRight of this file; part (2) just below is stated in terms of it. Part (1) for the other objectwise tensor product in the tree, Stacks.tensorRight of StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorExactness, is Stacks.IsFlat |
| [05ND](https://stacks.math.columbia.edu/tag/05ND) | `IsFlat` | the definition: F is flat when G ↦ G ⊗_{O_X} F is exact |
| [03ER](https://stacks.math.columbia.edu/tag/03ER) | `IsFlat` | part (3), over Stacks.SheafOfModules.Tensor.ringSheaf; cf. Stacks.SheafOfModules.IsFlat |
| [08M5](https://stacks.math.columbia.edu/tag/08M5) | `IsFlat` | flatness over a morphism of ringed topoi: this predicate for the pullback ring |
| [03ER](https://stacks.math.columbia.edu/tag/03ER) | `IsFlatMap` | part (4) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 IV 12.10 | `tensorObj` | special case |
| SGA | 4 V 1.1 | `IsFlat` | commutative case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Modules/Flat.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 7 are kept. The 6 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.SheafOfModules.PresheafOfModules.IsFlatMap`, `AlgebraicGeometry.SheafOfModules.PresheafOfModules.tensorHom`, `AlgebraicGeometry.SheafOfModules.PresheafOfModules.tensorHom_app_tmul`, `AlgebraicGeometry.SheafOfModules.PresheafOfModules.tensorHom_comp`, `AlgebraicGeometry.SheafOfModules.PresheafOfModules.tensorHom_id`, `AlgebraicGeometry.SheafOfModules.PresheafOfModules.tensorHom_id_right`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
