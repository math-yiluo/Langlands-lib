# Elementary fibration neighbourhoods over an algebraically closed field

Module `StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.ElementaryFibrationNeighbourhoodExists`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let k be algebraically closed and let `X → Spec k` be smooth of relative dimension `d ≥ 1`, with X irreducible. The theorem `Stacks.EtaleCohomology.existsElementaryFibrationNeighbourhood` proves `ExistsElementaryFibrationNeighbourhood k`: for each closed point x ∈ X there are an open U containing x and an elementary fibration `U → S` compatible with the structure morphisms to Spec k, where S is affine, irreducible and smooth over k of relative dimension `d − 1`.

The proof applies `existsElementaryFibrationNeighbourhood_of_goodSections` to the imported theorems `AlgebraicGeometry.GoodNeighbourhood.existsGoodSections` (good sections through a closed point of a normal projective compactification) and `AlgebraicGeometry.GoodNeighbourhood.incidenceFromGoodSections` (the incidence construction). The conclusion is one fibration around each closed point, not an iterated tower of fibrations.

Reference: SGA 4, Tome 3, Exposé XI, Proposition 3.3 (pointwise fibration step).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/EtaleCohomology/Duality/ElementaryFibrationNeighbourhoodExists.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
