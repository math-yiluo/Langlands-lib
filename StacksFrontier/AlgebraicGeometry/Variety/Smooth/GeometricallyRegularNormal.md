# Smooth schemes over a field are geometrically normal

Module `StacksFrontier.AlgebraicGeometry.Variety.Smooth.GeometricallyRegularNormal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isGeometricallyNormal_of_smooth`: if `f : X ⟶ Spec k` is smooth, then f is geometrically normal. After extending the field, smoothness persists under base change, and the resulting scheme is regular by smoothness over the new field (a private lemma). Regular schemes are normal, so the criterion `geometricallyNormal_tfae`, through normality of the base change along finite purely inseparable extensions, applies.

The module docstring also announces geometric regularity of smooth schemes; that result is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [056T](https://stacks.math.columbia.edu/tag/056T) | `isGeometricallyNormal_of_smooth` | geometrically normal |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 1 II 3.1 | `isGeometricallyNormal_of_smooth` | base a field, normal |
| EGA | IV 7.3.9 | `isGeometricallyNormal_of_smooth` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Smooth/GeometricallyRegularNormal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isGeometricallyRegular_of_smooth`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 4 others belong to declarations left out.
