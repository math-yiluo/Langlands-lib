# Smoothness and regularity at a point with separable residue field

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.FibreRegularity`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `f : X ⟶ Spec k` locally of finite type over a field, suppose the induced field extension `κ(x)/k` is separable in the sense of `Algebra.StacksIsSeparableExtension`, which also allows transcendental extensions. Then smoothness at x, in the infinitesimal lifting sense, is equivalent to regularity of the local ring 𝒪_{X,x} (`AlgebraicGeometry.smoothAt_iff_isRegularLocalRing_stalk`).

Identify the stalk on an affine chart with the localization of a finite-type k-algebra at the point's prime. Formal smoothness of the residue field extension transports across the chart identifications, so the local algebra criterion applies and identifies formal smoothness of the stalk map with regularity. The module docstring also announces results on smoothness of a flat morphism at a point of a regular fibre; the file does not hold them.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 17.15.1 | `smoothAt_iff_isRegularLocalRing_stalk` |  |
| EGA | IV 17.15.9 | `smoothAt_iff_isRegularLocalRing_stalk` | a) |
| SGA | 1 II 5.10 | `smoothAt_iff_isRegularLocalRing_stalk` | more general |
| SGA | 1 II 5.3 | `smoothAt_iff_isRegularLocalRing_stalk` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Smooth/FibreRegularity.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 2 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.smoothAt_fiberι_of_isField_stalk`, `AlgebraicGeometry.smoothAt_fiberι_of_isRegularLocalRing_stalk`, `AlgebraicGeometry.smoothAt_of_map_maximalIdeal_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 5 others belong to declarations left out.
