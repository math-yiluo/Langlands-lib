# The ideal-power short exact sequence

Module `StacksFrontier.AlgebraicGeometry.FormalFunctions.IdealPowerShortExact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme `X`, an ideal sheaf `I`, an `𝒪_X`-module `M` and `n ≥ 0`, `idealPowerQuotientShortComplex` is the inclusion `IⁿM ↪ M` followed by the cokernel projection to `M/IⁿM`. `idealPowerQuotientShortComplex_shortExact` applies the short exactness of a monomorphism followed by its cokernel in the category of `𝒪_X`-modules.

For `n ≤ m`, `idealPowerQuotientShortComplexMap` maps the sequence at exponent `m` to the sequence at `n`. Its components are the submodule inclusion `IᵐM ↪ IⁿM`, the identity of `M`, and the quotient map `M/IᵐM → M/IⁿM`. Commutativity follows from compatibility of the submodule inclusions and the defining compatibility of the quotient projections.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalFunctions/IdealPowerShortExact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
