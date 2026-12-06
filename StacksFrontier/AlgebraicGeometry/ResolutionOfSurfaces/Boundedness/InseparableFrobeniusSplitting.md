# Frobenius splittings for fields, power series and complete regular local rings

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Boundedness.InseparableFrobeniusSplitting`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For prime `p` and a field `k` of characteristic `p`, `exists_frobeniusSplitting_field` constructs an additive `θ` with `θ(aᵖ z) = a θ(z)` and `θ(1) = 1`. Choose a `kᵖ`-linear retraction of `kᵖ ↪ k`, then compose with the inverse of Frobenius onto `kᵖ`; `k` need not be perfect.

`exists_frobeniusSplitting_mvPowerSeries` applies the field splitting to the coefficients indexed by exponent vectors divisible by `p` and divides those exponents by `p`. The coefficient formula for multiplication by a `p`-th power (`coeff_frobenius_mul_smul`) gives the same semilinearity and normalization. `exists_frobeniusSplitting_of_isRegularLocalRing` transports this construction through the power-series description over the residue field (Cohen structure theorem, Tag 0C0S) of a regular local ring of characteristic `p` that is complete for its maximal ideal; completeness is a hypothesis of this result.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Boundedness/InseparableFrobeniusSplitting.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
