# Upper cohomological bounds for derived functors

Module `StacksFrontier.AlgebraicGeometry.Duality.AffineVanishing.UpperBounds`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a scheme, B an abelian category with exact countable products, F : Mod(𝒪_X) → B additive and preserving countable products, and RF its total right derived functor. Assume RᵖF(M) = 0 for quasi-coherent M and all p ≥ N. For E with quasi-coherent cohomology, `AlgebraicGeometry.isLE_rightDerivedFunctor_obj_of_isZero_rightDerivedPlus` gives RF(E) ∈ D^{≤ b+N−1} when E ∈ D^{≤ b}. The canonical map Hⁱ(RF(E)) → Hⁱ(RF(τ_{≥ b−N+1}E)) is an isomorphism for i ≥ b, by `AlgebraicGeometry.isIso_homologyFunctor_map_rightDerivedFunctor_truncGEπ_of_isZero_rightDerivedPlus`. This comparison does not require E to be bounded above.

For bounded complexes the bound follows by induction on amplitude using the truncation triangle (`Stacks.SmallDerivedCategory.isLE_obj_of_isGE_of_isLE`). `AlgebraicGeometry.isDerivedLimit_truncGETower` presents E as the derived limit of its truncations from below. RF preserves this limit, and the product triangle gives a bound with one degree lost (`Stacks.SmallDerivedCategory.isLE_of_isDerivedLimit`). Applying that bound to τ_{≤ b−1}E and handling Hᵇ(E) separately removes the extra degree. The cohomology comparison follows from the truncation triangle at b−N+1, whose lower term has derived image vanishing in degrees i and i+1.

The two statements about X are stated for the standard model `CategoryTheory.HasDerivedCategory.standard` and for modules spelled `SheafOfModules X.ringCatSheaf`. The module docstring also lists a lower bound for derived limits; it is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08D4](https://stacks.math.columbia.edu/tag/08D4) | `isLE_rightDerivedFunctor_obj_of_isZero_rightDerivedPlus` | part (3), upper bound |
| [08D4](https://stacks.math.columbia.edu/tag/08D4) | `isIso_homologyFunctor_map_rightDerivedFunctor_truncGEπ_of_isZero_rightDerivedPlus` | part (2) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 2.13 | `isLE_obj_of_isGE_of_isLE` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/AffineVanishing/UpperBounds.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 19 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SmallDerivedCategory.isGE_of_isDerivedLimit`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
