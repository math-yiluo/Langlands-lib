# Fibre dimension of smooth morphisms and regular stalks

Module `StacksFrontier.AlgebraicGeometry.Picard.SmoothCurveLocalDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism smooth of relative dimension n, `fiberDimensionAt_eq_of_smoothOfRelativeDimension` computes the dimension of the fibre through each source point, at that point, to be n (Tag 0B9D in its docstring). A standard smooth chart presents the morphism as a relative global complete intersection, whose dimension is the number of variables minus the number of relations. Passing through the open chart preserves pointwise fibre dimension.

`localKrullDim_fiber_eq_of_smoothOfRelativeDimension` expresses this on the fibre over any base point. If every fibre is nonempty, `fiberDimension_eq_of_smoothOfRelativeDimension` gives dimension n for each whole fibre, taking the supremum of its pointwise dimensions. Independently, `StacksIsRegular.isRegularLocalRing_stalk` shows that a regular scheme has regular local stalk rings by identifying each stalk with a prime localization of the regular ring of an affine neighbourhood. The module docstring also announces results on schemes smooth of relative dimension one over a field, closed points, one-dimensional regular local rings and locally quasi-finite morphisms, which are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 VIB 4.4 | `fiberDimensionAt_eq_of_smoothOfRelativeDimension` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Picard/SmoothCurveLocalDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 5 are kept. The 8 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.IdealSheafData.discreteTopology_subscheme_comap_fiberι`, `AlgebraicGeometry.Scheme.IdealSheafData.isClosed_singleton_of_discreteTopology_subscheme`, `AlgebraicGeometry.locallyQuasiFinite_flat_locallyOfFinitePresentation_iff_of_isLocallyNoetherian`, `AlgebraicGeometry.topologicalKrullDimAt_eq_localKrullDim_affineOpen`, `AlgebraicGeometry.topologicalKrullDimAt_eq_one_of_smoothOfRelativeDimension_one`, `AlgebraicGeometry.topologicalKrullDimAt_eq_ringKrullDim_stalk_of_closed_point`, `AlgebraicGeometry.topologicalKrullDim_fiber_le_of_smoothOfRelativeDimension`, `IsRegularLocalRing.exists_isRegular_and_span_singleton_eq`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.IsRegular.isRegularLocalRing_stalk` is `AlgebraicGeometry.StacksIsRegular.isRegularLocalRing_stalk` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's 7 others belong to declarations left out.
