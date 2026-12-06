# Elementary fibrations

Module `StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.ElementaryFibration`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.IsElementaryFibration` is a proposition on a morphism `f : U → S`. Its field `exists_compactification` gives an open immersion `j : U ↪ X̄` and a morphism `f̄ : X̄ → S` extending f, smooth of relative dimension one, H-projective and geometrically irreducible. A reduced closed subscheme `Z ↪ X̄` has point set complementary to j(U), and `Z → S` is finite, étale and surjective.

The projectivity condition is a closed immersion into some ℙⁿ_S over S; the reduced boundary is required to meet every fibre. This file defines the predicate, not the existence of such compactifications for a particular `U → S`. The further dimension result mentioned in the module docstring is not in this file.

Reference: SGA 4, Tome 3, Exposé XI, Définition 3.1.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4½ Arcata 3.4.2 | `IsElementaryFibration` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GoodNeighbourhood/ElementaryFibration.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.IsElementaryFibration.exists_compactification_smoothOfRelativeDimension`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
