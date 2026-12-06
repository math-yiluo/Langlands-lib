# Freeness and finite generation of pullback stalks

Module `StacksFrontier.AlgebraicGeometry.Modules.StalkFreePullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For p : Y ⟶ X, an 𝒪_X-module F, and y ∈ Y, the stalk of p^*F is the scalar extension from 𝒪_{X,p(y)} to 𝒪_{Y,y} of F_{p(y)}. `free_stalk_pullback` and `finite_stalk_pullback` transport freeness and finite generation respectively along that identification. `finrank_stalk_pullback` shows that `Module.finrank` is unchanged when the original stalk is free, using a chosen equality p(y) = x to name the original stalk.

`coproductUnitIsoFree` identifies the coproduct of r copies of 𝒪_X with the free sheaf on `ULift (Fin r)`. By `freeAndFinite_stalk_coproductUnit`, its stalks are finite and free: the free sheaf is finite locally free, and the stalks of a finite locally free module are finite free. `free_stalk_coproductUnit` is the freeness half.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/StalkFreePullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
