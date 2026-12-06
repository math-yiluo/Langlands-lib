# Filteredness of finite-type quasi-coherent subobjects

Module `StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.FiniteTypeSubobjects`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`FiniteTypeQuasicoherentSubobject` selects the subobjects of `F` on a scheme whose domains are quasi-coherent and finite type (`finiteTypeQuasicoherentSubobjectProperty`). `finiteTypeQuasicoherentSubobjectFunctor` takes their domains, and `finiteTypeQuasicoherentSubobjectCocone` maps them to `F` by their inclusions.

`unit_isQuasicoherent_and_isFiniteType`: the structure sheaf is quasi-coherent and of finite type, being free on one generator. `finiteType_biprod` gives finite type of a binary biproduct of finite-type modules, since finite type is stable under extensions and the biproduct is a split extension. `imageSubobject_isQuasicoherent`: the image of a map is quasi-coherent if source and target are, because the largest quasi-coherent subobject of the image receives the source and so its inclusion is an isomorphism; `imageSubobject_isFiniteType`: the image is of finite type if the source is, as a quotient of it. Thus any two objects have a common upper bound: the image in `F` of their biproduct, which is quasi-coherent by `directSum_isQuasicoherent`. The image of the zero map from the structure sheaf gives nonemptiness and the subobject category is thin, giving `finiteTypeQuasicoherentSubobject_isFiltered` for quasi-coherent `F`. The file does not assert that the cocone is a colimit.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01PG](https://stacks.math.columbia.edu/tag/01PG) | `finiteTypeQuasicoherentSubobject_isFiltered` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/FiniteTypeSubobjects.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
