# Locally principal closed subschemes of an integral scheme

Module `StacksFrontier.AlgebraicGeometry.Divisors.IntegralLocallyPrincipal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If ideal-sheaf data I on a scheme X has zero ideal on an affine open, `coe_le_support_of_ideal_eq_bot` puts the open inside the support of I. On integral X, `ideal_ne_bot` shows that `I ≠ ⊥` implies that the ideal of I on every nonempty affine open is nonzero: a nonempty open is dense, so a zero ideal there forces the closed support to be all of X, and on a reduced scheme that gives `I = ⊥`.

`isEffectiveCartierDivisor_of_isLocallyPrincipal` concludes that on integral X, a locally principal I with `I ≠ ⊥` is an effective Cartier divisor. Its local generators on nonempty affine neighbourhoods are nonzero elements of domains, hence nonzerodivisors, so the criterion `isEffectiveCartierDivisor_of_forall_mem_support` (Tag 01WS, from nonzerodivisor generators to an effective Cartier divisor) applies. Since ⊥ is the zero ideal sheaf, the assumption excludes the whole scheme X as a closed subscheme, not the empty closed subscheme.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/IntegralLocallyPrincipal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
