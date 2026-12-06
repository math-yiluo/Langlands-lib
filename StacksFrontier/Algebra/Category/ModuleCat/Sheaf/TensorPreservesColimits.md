# Tensoring with a sheaf of modules preserves colimits

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPreservesColimits`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a sheaf of commutative rings on a site `(C, J)` and `F` a sheaf of `R`-modules. The file proves that `G ↦ F ⊗_R G` on sheaves of modules preserves colimits. The tensor product of sheaves (`Stacks.SheafOfModules.Tensor.sheafTensor`, defined elsewhere in the library) is the sheafification of the objectwise tensor product of presheaves (`PresheafOfModules.tensorBifunctor`), and the proof treats the presheaf level and the passage through sheafification separately.

## Main results

- `tensorLeft_preservesColimits` (also an instance): for `R : Sheaf J CommRingCat.{w}` and `F` a sheaf of modules in universe `z`, tensoring with `F` preserves colimits of size `(a, z)`: index categories with objects in `z` and morphisms in an arbitrary universe `a`. Hypotheses: `J.WEqualsLocallyBijective AddCommGrpCat.{z}` and `HasWeakSheafify J AddCommGrpCat.{z}`.
- `TensorLocalization.W_whiskerRight`: if `f : A ⟶ B` of presheaves of modules is locally bijective (lies in `J.W`), so is `f ⊗ 𝟙 X` for every presheaf of modules `X`. Its halves are `W_whiskerRight_isLocallySurjective`, which needs only local surjectivity of `f`, and `W_whiskerRight_isLocallyInjective_of_W`.
- `tensorSheafificationIsoGeneral`: tensoring on the left with the underlying presheaf of `F` and then sheafifying is naturally isomorphic to sheafifying first and then applying `F ⊗ -`. It rests on `sheafification_inverts_tensorLeft`: if sheafification inverts `f`, it inverts `F ⊗ f`.
- Helpers: `moduleTensorLeft` and `moduleTensorAdjunction` (the functor `N ↦ M ⊗ N` on modules, universes independent, as a left adjoint), and `tensorCommIso` (left and right tensoring by a presheaf of modules agree).

## Proof

At the presheaf level colimits are computed objectwise and `M ⊗ -` is a left adjoint. Passing to sheaves reduces, through the sheafification adjunction, to the comparison isomorphism above, hence to `W_whiskerRight`. Local surjectivity is a sieve argument on pure tensors. For local injectivity, the relation satisfied by a section killed by `f ⊗ 1` is captured in a finitely generated submodule, whose generators are lifted along `f` on a covering sieve; right exactness of the tensor product of modules then writes the restricted section as a sum of tensors `k ⊗ y` with `f k = 0`, each vanishing on a covering sieve because `f` is locally injective.

## Watch for

- Colimit preservation is stated for colimits of size `(a, z)`, with objects of the index category in the module universe `z`. The ring universe `w` and the module universe `z` are independent.
- The comments note that the ringed-space form is the case of the site of open sets of a space; it is not stated separately here.

## References

Tag 05NB is the colimit statement. Tags 05NA and 03ER give the tensor and flatness context.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05NB](https://stacks.math.columbia.edu/tag/05NB) | `tensorLeft_preservesColimits` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 5 V 1.2.1 | `tensorLeft_preservesColimits` | inductive limits |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorPreservesColimits.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 19 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.TensorColimits.TensorLocalization.tensorObj_map_tmul`, `Stacks.SheafOfModules.TensorColimits.TensorLocalization.tensorRight_map_tmul`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
