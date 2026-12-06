# Good sections through a point

Module `StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.GoodSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For sections vᵢ of an invertible sheaf L, `partialIdeal` cuts out `Cₘ = V(v₁, …, vₘ)`, using the supremum of their zero ideals. `SubschemeSmoothAt` means the point lifts to the closed subscheme and has an open neighbourhood there smooth of the indicated relative dimension.

Write `C = C_{d-1}` and let Y be the reduced closed complement of W in X. `GoodSections` requires x ∈ C and x to lie outside the support of V(w₀). For 0 ≤ m ≤ d − 1, along C each Cₘ is smooth of relative dimension d − m; along C ∖ W, each Y ∩ Cₘ is smooth of relative dimension d − 1 − m. The intersection C ∩ V(w₀) is nonempty, lies in W, and is smooth of relative dimension zero.

`ExistsGoodSections` requires these sections for every normal integral H-projective k-scheme with a closed point x in an open W smooth of relative dimension d ≥ 1. This file defines the property; it does not prove existence.

Reference: SGA 4, Tome 3, Exposé XI, Proposition 3.3.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GoodNeighbourhood/GoodSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
