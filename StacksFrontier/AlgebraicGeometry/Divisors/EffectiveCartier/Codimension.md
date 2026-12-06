# Codimension one at a component of a Cartier divisor

Module `StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.Codimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `D` be an effective Cartier divisor on a locally Noetherian scheme `X`, and let `ξ` be the generic point of an irreducible component of `D`. The theorem `ringKrullDim_stalk_eq_one_of_isEffectiveCartierDivisor` says that the local ring of `X` at the image of `ξ` has Krull dimension one. The bound "at most one" for a component of a closed subscheme that is only locally principal, announced in the module docstring, is not in this file.

In an affine chart containing the image of `ξ`, the divisor is cut out by one nonzerodivisor. A generic point of a component corresponds to a prime minimal over that principal ideal: a smaller prime containing it would give a more general point of the divisor. The principal ideal theorem bounds the prime's height by one, and the nonzerodivisor condition gives the opposite bound. The affine local ring is the localization at that prime, whose Krull dimension is its height.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BCN](https://stacks.math.columbia.edu/tag/0BCN) | `ringKrullDim_stalk_eq_one_of_isEffectiveCartierDivisor` | part (2) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/EffectiveCartier/Codimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 5 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.chart_prime_minimal`, `AlgebraicGeometry.ringKrullDim_stalk_le_one_of_isLocallyPrincipal`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
