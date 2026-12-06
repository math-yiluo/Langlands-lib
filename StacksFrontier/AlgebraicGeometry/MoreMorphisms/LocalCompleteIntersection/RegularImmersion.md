# Koszul-regular immersions are local complete intersections

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.LocalCompleteIntersection.RegularImmersion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an immersion i : X ↪ S that is Koszul-regular, `AlgebraicGeometry.isLocalCompleteIntersectionMorphism_of_isKoszulRegularImmersion` proves that i is a local complete intersection morphism. An immersion is of finite type at each point by the affine-open criterion. The required factorization takes the immersion restricted over the top open of S followed by the top inclusion, which is an isomorphism and hence smooth. Restriction preserves Koszul regularity. The module docstring also announces the corollary for regular immersions, which is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [069L](https://stacks.math.columbia.edu/tag/069L) | `isLocalCompleteIntersectionMorphism_of_isKoszulRegularImmersion` | Koszul-regular immersion |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 5 III 6.8 | `isLocalCompleteIntersectionMorphism_of_isKoszulRegularImmersion` | Direction |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/LocalCompleteIntersection/RegularImmersion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isLocalCompleteIntersectionMorphism_of_isRegularImmersion`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
