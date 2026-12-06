# Invertible sheaves and local freeness of rank one

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleRankOne.Characterization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space whose structure sheaf has local-ring stalks at all points, and let L be an `𝒪_X`-module. `Stacks.SheafOfModules.isInvertible_iff_isFiniteLocallyFreeOfRank_one` says that L is tensor-invertible if and only if it is finite locally free of rank one. The proof combines `Invertible.isFiniteLocallyFreeOfRank_one_of_isInvertible` with `Invertible.isInvertible_of_isFiniteLocallyFreeOfRank_one`; only the forward implication uses the local-ring assumption. `isInvertible_iff_isFiniteLocallyFreeOfRank_one_algebraicGeometry` transports the same criterion through `isInvertible_iff_algebraicGeometry` to the other predicate for invertibility. Rank one is local: there is no claim that `L ≅ 𝒪_X` globally.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/InvertibleRankOne/Characterization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
