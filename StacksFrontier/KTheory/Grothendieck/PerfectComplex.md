# Euler characteristics of perfect complexes

Module `StacksFrontier.KTheory.Grothendieck.PerfectComplex`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring R, the alternating sum of the classes of the terms of a bounded finite projective cochain complex defines a class of its derived object in `K0 R`.

The private definition `eulerCharComplex` forms the signed sum of the term classes. `K0.exists_eulerChar_perfect` gives a function on objects satisfying `StacksDraft.Perfect.IsPerfect`. For any representative P of a perfect object with finite projective terms supported in [a, b], its value is the sum of (−1)ⁱ[Pⁱ] over that interval. Shifting by n preserves perfectness and multiplies the class by (−1)ⁿ. In a distinguished triangle X → Y → Z → X[1] with all three objects perfect, the class of Y is the sum of the classes of X and Z.

The proof shows that a bounded acyclic complex of finite projectives is contractible. Its cocycles are finite projective retracts, and the short exact sequences of cocycles and terms make the alternating sum cancel. K-projectivity lifts derived morphisms to cochain maps. The mapping cone formula then gives both independence of the representative and additivity on distinguished triangles.

The public theorem gives existence of the function on the subtype of perfect objects and assumes perfectness at each vertex in the triangle formula. Module carriers are in the ring universe, and the derived-category model is an instance parameter.

Tag 0AFY gives the Euler characteristic result; a place in SGA is in the table below.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0AFY](https://stacks.math.columbia.edu/tag/0AFY) | `K0.exists_eulerChar_perfect` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 0 3.1 | `K0.exists_eulerChar_perfect` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/KTheory/Grothendieck/PerfectComplex.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 39 declarations of the source file 38 are kept. The 1 left out are not needed by the results for which the extract is made: `eulerCharComplex_eq_of_iso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
