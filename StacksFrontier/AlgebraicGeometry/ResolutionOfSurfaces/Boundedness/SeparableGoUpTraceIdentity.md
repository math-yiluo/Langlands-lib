# A trace identity with integral coefficients

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Boundedness.SeparableGoUpTraceIdentity`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A → B be a finite map of domains with A integrally closed, and suppose a compatible pair of fraction fields K ⊆ L gives a finite separable extension. Choose a K-basis of L from B. Its trace matrix has entries in A by integrality and nonzero determinant d by separability. The columns of the adjugate give elements eⱼ of B such that dσ = ∑ⱼ Tr(bⱼσ)eⱼ for all σ ∈ L (`Stacks.Trace.exists_traceIdentity_of_model`).

Theorem `traceIdentity_transfer` transports the identity along the canonical fraction-field equivalences, using compatibility of the trace with the pair of equivalences. Thus `exists_traceIdentity` yields one choice of coefficients that works in every compatible fraction-field model in its stated universe.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Boundedness/SeparableGoUpTraceIdentity.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
