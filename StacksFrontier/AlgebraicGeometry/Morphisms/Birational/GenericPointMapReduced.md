# Generic-point data for rational maps from reduced schemes

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Birational.GenericPointMapReduced`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a reduced source in the finite-component context and a target locally of finite type over the base, the generic-point map for rational maps over the base is bijective (`bijective_genericPointMapForRationalMaps_of_isReduced`). Injectivity is `genericPointMapForRationalMaps_injective`. For surjectivity, pass to the disjoint irreducible opens containing the generic points. Each such open is irreducible and, by reducedness, reduced, so `exists_open_morphism_inducing_localHom_of_isReduced` extends compatible local data at its generic point to a morphism on an open neighbourhood, which is dense. `surjective_genericPointMap_iff_components` then gives surjectivity.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BX8](https://stacks.math.columbia.edu/tag/0BX8) | `bijective_genericPointMapForRationalMaps_of_isReduced` | reduced_source_bijectivity |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 20.2.11 | `bijective_genericPointMapForRationalMaps_of_isReduced` | (ii) reduced case |
| EGA | I 7.1.11 | `bijective_genericPointMapForRationalMaps_of_isReduced` | bijectivity, X reduced |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Birational/GenericPointMapReduced.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
