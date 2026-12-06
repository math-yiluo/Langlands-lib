# Cardinal bounds and local surjectivity for sheaf maps

Module `StacksFrontier.AlgebraicGeometry.CardinalGeneration.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme X, `cardinalBound X` is its size `X.size`, the cardinal of Gabber's theorem (Tag 077N); `aleph0_le_cardinalBound` and `mk_affineOpens_le_cardinalBound` bound ℵ₀ and the number of affine opens by it. For a monomorphism of `𝒪_X`-modules, `injective_app_of_mono` makes each section map injective because the functor to presheaves preserves monomorphisms.

`isIso_of_mono_of_locallySurjective` shows that a monomorphism is an isomorphism if every section of the target lifts locally around each point. The lifts agree on overlaps by injectivity, so they glue to a section of the source, and its image is the given section because the two agree on the cover.

The module docstring also announces the category of cardinally generated quasi-coherent subobjects with its cocone and colimit, the bound of the cardinality of the sections over each affine open by `cardinalBound X`, and the flatness of restriction between two affine opens; those are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [077N](https://stacks.math.columbia.edu/tag/077N) | `cardinalBound` | cardinal |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CardinalGeneration/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 7 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.CardinalGeneration.CardinalGeneratedQuasicoherentSubobject`, `Stacks.AlgebraicGeometry.CardinalGeneration.cardinalGeneratedQuasicoherentSubobjectCocone`, `Stacks.AlgebraicGeometry.CardinalGeneration.cardinalGeneratedQuasicoherentSubobjectFunctor`, `Stacks.AlgebraicGeometry.CardinalGeneration.cardinalGeneratedQuasicoherentSubobjectProperty`, `Stacks.AlgebraicGeometry.CardinalGeneration.essentiallySmall_cardinalGeneratedQuasicoherentSubobject`, `Stacks.AlgebraicGeometry.CardinalGeneration.flat_presheaf_map_of_isAffineOpen`, `Stacks.AlgebraicGeometry.CardinalGeneration.hasColimitsOfShape_cardinalGeneratedQuasicoherentSubobject`, `Stacks.AlgebraicGeometry.CardinalGeneration.mk_sections_le_cardinalBound`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
