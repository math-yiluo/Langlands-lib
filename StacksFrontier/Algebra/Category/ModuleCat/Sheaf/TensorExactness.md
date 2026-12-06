# The objectwise tensor product of presheaves of modules and sheafification

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorExactness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let O be a presheaf of commutative rings. The objectwise tensor product of two presheaves of O-modules assigns to U the tensor product over O(U) of their modules of sections.

## Main definitions and results

`Stacks.tensorObj` constructs this objectwise product; the declarations below are in the namespace `Stacks`. On pure tensors its restriction maps restrict both factors. The two module universes are independent of each other and of the ring universe; the product lives in the maximum of the two module universes. `tensorRight` fixes the second factor and varies the first, whereas `tensorMapRight` applies a morphism in the second factor.

`tensorHomEquiv` identifies morphisms from the objectwise tensor with bilinear maps on sections that commute with restriction. Under this correspondence, precomposing with a tensored morphism is precomposing the bilinear maps in the corresponding variable. If that morphism is locally bijective on underlying abelian presheaves, the bilinear maps into a sheaf extend uniquely. The sheafification adjunction and the criterion that a morphism inducing bijections by precomposition into every target is invertible then give `isIso_sheafification_map_tensorRight_map` and `isIso_sheafification_map_tensorMapRight`.

The comparison assumes a locally bijective map from the underlying ring presheaf of O to a sheaf of rings and weak sheafification of abelian groups, inverting exactly the locally bijective morphisms, in the tensor product's module universe. `W_toPresheaf_map_of_isIso` converts a module sheafification isomorphism to a sheafification equivalence of underlying abelian presheaves. In particular, `isLocallyInjective_tensorRight_map` gives local injectivity in the first variable when the original morphism is locally bijective. The module docstring lists further local injectivity and surjectivity lemmas and a presheaf flatness definition that are not stated here.

`Stacks.SheafOfModules.IsFlat` defines flatness by requiring tensoring on the right with the given sheaf to preserve finite limits and finite colimits. With full sheafification of abelian groups, `sheafTensorRight_shortExact_of_flat_factor` applies this exact functor to a short exact sequence. The **fixed tensor factor** must be flat. This is not Tag 03EX, where it is the final term of the sequence that is flat.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03ER](https://stacks.math.columbia.edu/tag/03ER) | `SheafOfModules.IsFlat` | part (3), for Stacks.sheafTensorRight, the sheafified tensor product over Stacks.commRingSheafToRingSheaf. Part (3) over Stacks.SheafOfModules.Tensor.ringSheaf is AlgebraicGeometry.SheafOfModules.IsFlat, which is also where part (4) of the tag is registered |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorExactness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 37 declarations of the source file 33 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.IsFlat`, `Stacks.isLocallyInjective_tensorMapRight`, `Stacks.isLocallySurjective_tensorMapRight`, `Stacks.isLocallySurjective_tensorRight_map`.
- 6 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
