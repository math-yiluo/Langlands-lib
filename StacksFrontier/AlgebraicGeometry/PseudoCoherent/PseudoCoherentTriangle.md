# Pseudo-coherence in mapping cones and distinguished triangles

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.PseudoCoherentTriangle`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isPseudoCoherentComplexFrom_mappingCone` shows that the mapping cone of A → B is m-pseudo-coherent if A is (m+1)-pseudo-coherent and B is m-pseudo-coherent. Near a point, `exists_common_approximations` gives strictly perfect approximations of A and B over a common open; `exists_bounded_approximation` replaces the first by its stupid truncation in degrees ≥ m + 1 (through the inclusion `CochainComplex.stupidTruncGEIncl`), so that it vanishes below m + 1 and lifts up to homotopy through the second over a smaller open. The cone of the lift is strictly perfect, and by the five lemma the induced map of cones (`exists_pseudoCoherent_mappingCone_map`) has the required isomorphisms above m and epimorphism in degree m.

`isPseudoCoherentFrom_obj₃_of_distinguished` (Stacks 08CD part (1)) gives the corresponding implication for a distinguished triangle K → L → M in the derived category: `exists_pseudoCoherent_cone_model` writes the triangle as a mapping-cone triangle of complexes that are pseudo-coherent as complexes, by Stacks 08CC part (2). If the first and third terms are both m-pseudo-coherent, `isPseudoCoherentFrom_obj₂_of_distinguished` gives the same for the middle term by rotation and the shift rule: `IsPseudoCoherentComplexFrom.shift` and `IsPseudoCoherentFrom.shift` say that shifting by n turns an m-pseudo-coherent complex or object into an (m − n)-pseudo-coherent one, and `IsPseudoCoherentFrom.ofIso` transports the property along isomorphisms. The file also gives preservation of strict perfection under shifts and stupid truncation from below (`isStrictlyPerfect_shift`, `isStrictlyPerfect_stupidTruncGE`).

The module docstring states and announces part (3) of Stacks 08CD as well (the first term is (m+1)-pseudo-coherent if the second is (m+1)-pseudo-coherent and the third m-pseudo-coherent); that result is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08CD](https://stacks.math.columbia.edu/tag/08CD) | `isPseudoCoherentFrom_obj₃_of_distinguished` | part (1) |
| [08CD](https://stacks.math.columbia.edu/tag/08CD) | `isPseudoCoherentFrom_obj₂_of_distinguished` | part (2) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 11.5.1 | `stupidTruncGEIncl` |  |
| SGA | 6 I 2.5 | `IsPseudoCoherentComplexFrom.shift` | a), bounded clause |
| SGA | 6 I 2.5 | `isPseudoCoherentFrom_obj₂_of_distinguished` | b), ringed space |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/PseudoCoherentTriangle.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 22 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_obj₁_of_distinguished`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
