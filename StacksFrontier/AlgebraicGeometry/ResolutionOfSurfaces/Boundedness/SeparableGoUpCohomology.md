# A cohomology length bound from trace

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Boundedness.SeparableGoUpCohomology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finite surjective morphism `π : Y ⟶ X` of integral schemes with `X` normal over `f : X ⟶ Spec A`, suppose global functions `b₁, …, bₙ, e₁, …, eₙ` of `Y` and `d ∈ A` satisfy `d σ = ∑ⱼ Trace(bⱼ σ) eⱼ` for every `σ` in the function field of `Y`. Then `AlgebraicGeometry.SeparableGoUp.length_firstCohomology_le` bounds the `A`-length of `H¹(Y, 𝒪_Y)` by `n` times the length of `H¹(X, 𝒪_X)` plus the length of the `d`-torsion of `H¹(Y, 𝒪_Y)`.

The proof identifies `H¹(Y, 𝒪_Y)` with `H¹(X, π_* 𝒪_Y)` as `A`-modules (`firstCohomologyPushforwardEquiv`, for affine `π`) and sends a class to its `n` images under the maps induced by `Trace(bⱼ -)`. The trace identity makes the kernel `d`-torsion, and `Module.length_le_of_ker_le_torsionBy` turns this into the estimate. The file also supplies the induced maps `firstCohomologyBaseMap` and their compatibility with composition and finite sums.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Boundedness/SeparableGoUpCohomology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 8 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.SeparableGoUp.firstCohomologyBaseMap_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
