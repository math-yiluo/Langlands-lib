# Geometric normality over a field

Module `StacksFrontier.AlgebraicGeometry.Variety.Geometrically.Normal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For f : X → Spec k over a field and x ∈ X, `AlgebraicGeometry.IsGeometricallyNormalAt f x` means that for every field extension K/k (in the universe of k) and every point x' ∈ X_K over x, the local ring 𝒪_{X_K,x'} is normal. `IsGeometricallyNormal f` requires this at all x ∈ X. The lemmas `isGeometricallyNormalAt_iff` and `isGeometricallyNormal_iff` are the defining equivalences. Normality is imposed on the stalks of the base-changed schemes.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [038M](https://stacks.math.columbia.edu/tag/038M) | `IsGeometricallyNormalAt` | part (1) |
| [038M](https://stacks.math.columbia.edu/tag/038M) | `IsGeometricallyNormal` | part (2) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 6.7.6 | `IsGeometricallyNormalAt` |  |
| EGA | IV 6.7.8 | `IsGeometricallyNormalAt` |  |
| EGA | IV 6.7.6 | `IsGeometricallyNormal` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Geometrically/Normal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.IsGeometricallyNormal.at`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
