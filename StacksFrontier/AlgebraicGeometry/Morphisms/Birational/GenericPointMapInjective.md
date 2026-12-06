# Uniqueness of rational maps from generic stalk data

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Birational.GenericPointMapInjective`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`genericPointMapForRationalMaps_injective`: for schemes X and Y over S, where X has finitely many irreducible components with chosen generic points (a `GenericPointMapContext`), and Y ⟶ S locally of finite type, the map sending a rational map over S to its image points and local stalk maps at the generic points is injective.

Representatives of the two rational maps are restricted to the intersection of their domains, a dense open containing every generic point. At each generic point they have the same image and the same stalk map, so `exists_open_eq_of_stalkMap_eq` gives an open neighbourhood on which they agree. The union of these neighbourhoods contains all generic points, hence is dense, and the two maps agree on it. Reducedness of X is not required.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BX8](https://stacks.math.columbia.edu/tag/0BX8) | `genericPointMapForRationalMaps_injective` | injectivity |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 20.2.11 | `genericPointMapForRationalMaps_injective` | (i) |
| EGA | IV 20.3.7 | `genericPointMapForRationalMaps_injective` | injectivity |
| EGA | I 7.1.11 | `genericPointMapForRationalMaps_injective` | injectivity |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Birational/GenericPointMapInjective.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
