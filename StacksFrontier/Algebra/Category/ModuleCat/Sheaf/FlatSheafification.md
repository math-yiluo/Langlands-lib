# Flatness of the sheafification of a presheaf of modules

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FlatSheafification`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let O be a presheaf of commutative rings, O♯ a sheaf of commutative rings, and a : O ⟶ O♯ locally injective and locally surjective on the underlying ring presheaves. For a flat presheaf F of O-modules, `Stacks.SheafOfModules.FlatSheafification.isFlat_sheafification` proves that its module sheafification along a is flat. Presheaf flatness (`AlgebraicGeometry.SheafOfModules.PresheafOfModules.IsFlat`) is exactness of the objectwise right tensor functor; sheaf flatness (`AlgebraicGeometry.SheafOfModules.IsFlat`) is exactness of the sheaf right tensor functor.

Through the symmetry isomorphism `sheafTensorFlipIso`, the lemmas `sheafTensorRight_preservesZeroMorphisms` and `sheafTensorRight_preservesFiniteColimits` transfer the left-tensor results to the right tensor functor; the instances `locallyInjective_identity_ringCat` and `locallySurjective_identity_ringCat` allow sheafification along an identity there. Hence a sheaf of modules is flat as soon as tensoring with it preserves monomorphisms (`isFlat_of_sheafTensor_flip_map_mono`).

The lemma `moduleSheafification_map_mono_of_locallyInjective` says that a morphism of presheaves of modules whose underlying map of abelian presheaves is locally injective becomes a monomorphism after sheafification. In `sheafTensor_flip_map_mono`, a monomorphism of sheaves is sectionwise injective; tensoring the underlying presheaf map with F stays injective, by flatness, so its sheafification is a monomorphism. The comparison between sheafification and tensor products, with the counit isomorphisms, carries this to the sheaf tensor map (`productMap_mono_of_sheafificationIso`, `sheafTensor_map_eq_of_eq_id`).

The theorem assumes weak sheafification of abelian presheaves with the local-bijectivity characterization and that forgetting commutativity preserves the sheaf condition. Site, ring and module universes are independent. It takes a as data, not a particular construction of the sheafification of rings. The module docstring also announces a second criterion, using local objectwise flatness; it is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03ET](https://stacks.math.columbia.edu/tag/03ET) | `isFlat_sheafification` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FlatSheafification.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 11 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.FlatSheafification.isFlat_sheafification_of_locally_objectwise_flat`, `Stacks.SheafOfModules.FlatSheafification.locallyInjective_tensorMap_of_locallyFlat`, `Stacks.SheafOfModules.FlatSheafification.sheafTensorRight_preservesColimits`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
