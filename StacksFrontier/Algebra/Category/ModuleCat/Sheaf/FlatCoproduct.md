# A direct sum of flat sheaves of modules is flat

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FlatCoproduct`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `O` be a sheaf of commutative rings on a site `C` with weak abelian-group sheafification and locally bijective weak equivalences. Rings and modules live in the maximum of the object and morphism universes of `C`. In `Stacks.SheafOfModules.FlatCoproduct`, `isFlat_coproduct` gives flatness of a coproduct of flat sheaves of modules with indices in that universe. The theorem `isFlat_colimit` gives flatness of the colimit of a diagram of flat sheaves if colimits of its shape exist and are exact.

Flatness is the exactness of the endofunctor given by tensoring on the right, as spelled out by `isFlat_iff_exactFunctor_sheafTensor`. By `preservesColimitsOfShape_sheafTensor_flip`, the tensor bifunctor, read as a functor of its right argument into endofunctors, preserves colimits, checked pointwise from the colimit preservation of each G ⊗ ·. Thus the tensor endofunctor of the colimit is a colimit of exact endofunctors, which is exact by `exactFunctor_colimit`. For a coproduct, exactness of the discrete colimit is supplied by `hasExactColimitsOfShape_discrete`, using exact filtered colimits and the implication AB5 to AB4. The presheaf-level comparison lemmas that the implementation notes of the module docstring mention are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03EU](https://stacks.math.columbia.edu/tag/03EU) | `isFlat_coproduct` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FlatCoproduct.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 11 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.FlatCoproduct.tensorObjIso`, `Stacks.SheafOfModules.FlatCoproduct.tensorRightIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
