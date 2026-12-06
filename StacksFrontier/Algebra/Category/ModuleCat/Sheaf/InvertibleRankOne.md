# Invertible sheaves of modules and dual pairings

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleRankOne`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let O be a presheaf of commutative rings whose underlying ring presheaf is a sheaf, and let L be a sheaf of O-modules. The predicate `Stacks.SheafOfModules.IsTrivial` says L ≅ O, while invertibility means its tensor functor is an equivalence.

The construction `tensorLeftFunctorEquivalenceOfPairing` takes two presheaf pairings L.val ⊗ N.val ⟶ O and N.val ⊗ L.val ⟶ O that become isomorphisms after sheafification. Tensoring by L and by N then gives inverse equivalences, so `isInvertible_of_pairing` proves invertibility of L. The comparison `tensorLeftSheafifyFunctorMapIso` turns a map inverted by sheafification into a natural isomorphism of the sheafified tensor functors. The unit comparison `tensorLeftSheafifyFunctorUnitIso` identifies sheafified tensoring by O with the identity.

The theorem `isInvertible_iff_exists_tensor_iso_unit` characterizes invertibility by the existence of N with L ⊗ N ≅ O in module sheaves. In one direction choose a preimage of O under the equivalence. In the other, compose the isomorphism with the sheafification unit and use the braiding to obtain the two presheaf pairings. The theorem `isInvertible_of_isTrivial` and instance `isInvertible_unit` give the globally trivial case.

The sheaf tensor is the sheafification of the presheaf tensor. The result uses weak sheafification for abelian presheaves and its local-bijectivity characterization, with ring and module values in the same universe, independent of the site universes. Invertibility of all locally trivial modules is not proved in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0B8K](https://stacks.math.columbia.edu/tag/0B8K) | `isInvertible_iff_exists_tensor_iso_unit` | (1) ⟺ (2) |
| [0B8N](https://stacks.math.columbia.edu/tag/0B8N) | `isInvertible_iff_exists_tensor_iso_unit` | (1) ⟺ (2) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/InvertibleRankOne.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 12 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.tensorLeftSheafifyFunctorMapIso_hom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
