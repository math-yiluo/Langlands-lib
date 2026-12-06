# Pullback preserves stalkwise generation

Module `StacksFrontier.AlgebraicGeometry.StalkwiseGeneration.Pullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X → Y` be a morphism of schemes, L an invertible `𝒪_Y`-module, and `(s_i)` a family of global sections generating every stalk of L. `AlgebraicGeometry.generatesStalks_pullbackGlobalSections` says that `(f^*s_i)` generates every stalk of `f^*L`. At each `x ∈ X`, some `s_i` is nonzero in the residue-field fiber at `f(x)`, since the stalk is free of rank one and the family generates it. Its pullback remains nonzero in the fiber at x and hence generates the rank-one stalk there. No flatness or finite-type hypothesis is imposed on f.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/StalkwiseGeneration/Pullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
