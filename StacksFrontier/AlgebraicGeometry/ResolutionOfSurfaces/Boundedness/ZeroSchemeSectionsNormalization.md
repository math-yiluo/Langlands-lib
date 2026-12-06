# Bounding sections of a principal zero scheme by normalization

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Boundedness.ZeroSchemeSectionsNormalization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a two-dimensional Noetherian normal local domain, let c be nonzero with A/(c) reduced, and let X be a normal modification of its spectrum. If Z is cut out by c on X, then the cokernel of A → H⁰(Z, 𝒪_Z) has length at most that of the normalization of A/(c) modulo A/(c): `AlgebraicGeometry.length_quotient_baseToZeroSchemeSections_le_of_isReduced`.

The proof uses the points of X over the minimal primes of (c) and the isomorphism over the punctured spectrum to represent a section by one fraction, giving an A-linear map `AlgebraicGeometry.ZeroScheme.psi` from H⁰(Z, 𝒪_Z) to the total ring of fractions of A/(c). Its denominator avoids all those minimal primes. The fractions are integral over A/(c) (`ZeroScheme.isIntegral_psi`), and a fraction lying in A/(c) comes from a base section (`ZeroScheme.eq_base_of_psi_eq`); this gives the injection on cokernels. With A Nagata, `exists_uniform_bound_length_quotient_baseToZeroSchemeSections` feeds this estimate into `exists_bound_length_quotient_baseToZeroSchemeSections` (reduced-quotient estimate and divisibility transfer) and yields a uniform finite bound for every nonzero element, without assuming its principal quotient reduced.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0AXJ](https://stacks.math.columbia.edu/tag/0AXJ) | `exists_uniform_bound_length_quotient_baseToZeroSchemeSections` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Boundedness/ZeroSchemeSectionsNormalization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
