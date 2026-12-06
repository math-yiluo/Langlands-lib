# Reducing a uniform length bound to a reduced principal quotient

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Boundedness.ZeroSchemeSectionsBound`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a two-dimensional Noetherian normal local domain, each nonzero a divides a power of some nonzero c with reduced principal quotient (`exists_ne_zero_isReduced_quotient_and_dvd_pow`). For a two-dimensional Nagata local domain with such a nonzero c in its maximal ideal, the quotient ring A/(c) has dimension one, and its normalization modulo A/(c), `normalizationCokernel`, has finite length (`exists_bound_length_normalizationCokernel`).

For a two-dimensional normal Nagata local domain, `exists_bound_length_quotient_baseToZeroSchemeSections` yields a uniform bound for the cokernel of A → H⁰(Z, 𝒪_Z), where Z is cut out by a nonzero a on a normal modification. It takes as the hypothesis `hsub` that, for nonzero c in the maximal ideal with A/(c) reduced, a bound on the normalization cokernel of A/(c) also bounds these geometric cokernels for c. The reduction uses the power divisibility above and the transfer of bounds along divisibility through the `a`-torsion of `H¹(X, 𝒪_X)`; for a unit `a` the cokernel vanishes.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0AXJ](https://stacks.math.columbia.edu/tag/0AXJ) | `exists_bound_length_quotient_baseToZeroSchemeSections` | `hsub` carries the subquotient step: `M_{X,c}` embeds into `B / (A ⧸ cA)` because the closure of `Z ∩ f⁻¹(U)` is a spectrum between them (Stacks 0AB7) and `H⁰(Z, 𝒪_Z)` injects on it (Stacks 0AXB, absent from this library) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Boundedness/ZeroSchemeSectionsBound.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
