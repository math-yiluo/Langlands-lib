# Invertible scheme modules and local freeness of rank one

Module `StacksFrontier.AlgebraicGeometry.ModuleDescent.InvertibleInput`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a scheme X, an `𝒪_X`-module is invertible (tensoring with it is an equivalence) exactly when it is finite locally free of rank one (`Stacks.ModuleDescent.isInvertible_iff_isFiniteLocallyFreeOfRank_one`). The implication to local freeness specializes the ringed-space theorem for local stalk rings, which schemes have automatically (`isFiniteLocallyFreeOfRank_one_of_isInvertible`). The converse uses the invertibility theorem for a rank-one locally free module (`isInvertible_of_isFiniteLocallyFreeOfRank_one`). The rank-one hypothesis is re-typed at the structure sheaf built from the scheme's own sheaf, which is the same sheaf under another spelling. The finite presentation of an invertible module, and the passage from a rank-one statement to the conclusion of Tag 0B8W on a limit of schemes, both of which the module docstring lists, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ModuleDescent/InvertibleInput.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 4 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.ModuleDescent.exists_isInvertible_of_exists_isFiniteLocallyFreeOfRank_one`, `Stacks.ModuleDescent.isFinitePresentation_of_isFiniteLocallyFreeOfRank_one`, `Stacks.ModuleDescent.isFinitePresentation_of_isInvertible`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
