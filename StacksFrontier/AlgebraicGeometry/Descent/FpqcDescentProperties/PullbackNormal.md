# Normality of a fibre product over a field

Module `StacksFrontier.AlgebraicGeometry.Descent.FpqcDescentProperties.PullbackNormal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over a field `k`, the fibre product of a geometrically normal scheme with a normal scheme is normal. This is `isNormal_pullback_of_isGeometricallyNormal` (Tag 06DG).

The lemma `algebra_isGeometricallyNormal_sections` gives geometric normality of the section algebra of each affine open in a geometrically normal scheme over `k`, with the algebra structure denoted by `sectionsAlgebra`; this is the implication (1) ⇒ (5) of Tag 038O. The proof reads the base changes to field extensions on affine spectra and transports normality to their rings. For the product, pairs of affine opens cover the fibre product by affine opens with tensor-product coordinate rings. The first section algebra is geometrically normal and the second normal, so the tensor-product normality theorem applies. Normality of those rings on the affine cover gives normality of the fibre product.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [06DG](https://stacks.math.columbia.edu/tag/06DG) | `isNormal_pullback_of_isGeometricallyNormal` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 6.14.1 | `isNormal_pullback_of_isGeometricallyNormal` | base = Spec of a field |
| EGA | IV 21.14.4 | `isNormal_pullback_of_isGeometricallyNormal` | more general |
| EGA | IV 7.3.9 | `isNormal_pullback_of_isGeometricallyNormal` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Descent/FpqcDescentProperties/PullbackNormal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
