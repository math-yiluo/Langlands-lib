# Finiteness and the normalization quotient of a local curve ring

Module `StacksFrontier.AlgebraicGeometry.Variety.DeltaInvariant.Normalization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If A is reduced and Nagata in this library's sense (`StacksIsNagataRing A`), its integral closure in its total ring of fractions `FractionRing A` is a finite A-module (`module_finite_integralClosure_fractionRing`), by the library's finiteness theorem for integral closures of reduced Nagata rings in essentially finite type extensions (`IsIntegralClosure.finite_of_essFiniteType_of_isReduced`). If A is moreover local with `ringKrullDim A = 1`, the quotient of the integral closure by the image of A has finite length (`isFiniteLength_integralClosure_quotient`).

The proof of the latter takes an element f whose radical span is the maximal ideal; f avoids the minimal primes and, A having depth one, inverting f gives the total ring of fractions. The integral closure has the same support as A and support dimension one, and the comparison map becomes surjective after localizing at a minimal prime, so the finite quotient is supported at the closed point alone, which gives finite length.

The module docstring also announces that the integral closure is normal and Nagata; neither result is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0C3S](https://stacks.math.columbia.edu/tag/0C3S) | `module_finite_integralClosure_fractionRing` | finiteness |
| [0C3S](https://stacks.math.columbia.edu/tag/0C3S) | `isFiniteLength_integralClosure_quotient` | finite length |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 7.6.1 | `module_finite_integralClosure_fractionRing` | more general |
| EGA | IV 7.6.1 | `isFiniteLength_integralClosure_quotient` | finiteness of A' over A |
| EGA | IV 7.8.3 | `isFiniteLength_integralClosure_quotient` | (vii), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/DeltaInvariant/Normalization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 5 are kept. The 2 left out are not needed by the results for which the extract is made: `isNagataRing_integralClosure_fractionRing`, `isNormalRing_integralClosure_fractionRing`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 2 others belong to declarations left out.
