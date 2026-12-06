# Finite-algebra factors at completed local rings

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Resolution.CompleteCaseStepAlgebra`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let S be a finite algebra over a Noetherian domain R₀, p a prime of R₀ with local ring Rₚ, and q a prime of S over p with local ring S_q. Suppose the completions Rₚ^ and S_q^ are domains, Rₚ has dimension at most two and S_q^ has dimension two. Then `exists_algebra_adicCompletion_finite_faithfulSMul_finrank_le` gives an Rₚ^-algebra structure on S_q^ that is finite with injective structure map, shows that Rₚ^ has dimension two, and bounds the rank of S_q^ over Rₚ^ by the rank of S over R₀.

The structure comes from S_q^ being a factor of the base change of S to Rₚ^ (Tag 07N9). The factor map is surjective, which gives finiteness and the rank bound, since base change preserves the rank. Going up gives dimension at least two for Rₚ^. Injectivity is `injective_of_isIntegral_of_ringKrullDim_eq_two`: an integral ring map from a Noetherian local domain of dimension two into a domain of dimension two is injective, since a nonzero element of the kernel would make the dimension drop.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Resolution/CompleteCaseStepAlgebra.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
