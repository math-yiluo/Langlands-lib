# Flat module sheaves with independent site universes

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FlatCoverOfSize`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `O` be a sheaf of commutative rings in universe `w` on a site, with weak abelian-group sheafification and locally bijective weak equivalences in that universe. The module sections have universe `w`, independently of the site.

In `Stacks.SheafOfModules.FlatCoproduct`, `isFlat_iff_exactFunctor_sheafTensor_ofSize` identifies flatness with exactness of right tensoring, and `isFlat_of_iso_ofSize` transports it along isomorphisms. The theorem `isFlat_colimit_ofSize` gives flatness of a colimit of flat sheaves for a shape in `Type 0` whose colimits exist and are exact. The tensor functor of the colimit is the colimit of the exact tensor functors because the tensor bifunctor preserves such colimits in its right argument (`preservesColimitsOfShape_sheafTensor_flip_ofSize`). In particular, `isFlat_biprod_ofSize` gives flatness of binary biproducts of flat sheaves, and `containsZero_isFlat_ofSize` gives a flat zero object by the empty coproduct.

The theorem `Stacks.SheafOfModules.FlatCover.exists_epi_from_isFlat_ofSize` gives an epimorphism from a flat module sheaf onto any module sheaf over `O`. It is `Stacks.SheafOfModules.FlatCover.exists_epi_from_isFlat` of another file, whose flat source is the sheafified free module presheaf on the underlying presheaf of sets. The word “cover” here specifies only a flat source and an epimorphism, not minimality.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FlatCoverOfSize.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
