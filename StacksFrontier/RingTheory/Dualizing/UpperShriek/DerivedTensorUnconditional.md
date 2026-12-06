# The upper shriek tensor formula in the ring universe

Module `StacksFrontier.RingTheory.Dualizing.UpperShriek.DerivedTensorUnconditional`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Dualizing.PolynomialPresentation.nonempty_upperShriekFunctor_iso_derivedTensorProduct` is the upper shriek tensor formula (Stacks 0BZU) read with modules in the same universe `u` as the rings. Let `f : R →+* A` be a ring map and `p` a polynomial presentation of it such that `A` is a perfect module over the polynomial ring `p.Poly`. Then there exists an isomorphism between the upper shriek functor of `p` and derived tensor product over `R` with `p.upperShriekFunctor.obj R₀`, where `R₀` is `R` placed in degree zero. The result is an existence statement, not a chosen isomorphism.

The proof is `Dualizing.PolynomialPresentation.upperShriekFunctor_iso_derivedTensorProduct`, which holds at any module universe, applied at `v = u`.

The module docstring also announces a canonical form of the formula, the local complete intersection case (Stacks 0E4B) and the case of a bijective ring map (Stacks 0C0H); none of these is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BZU](https://stacks.math.columbia.edu/tag/0BZU) | `nonempty_upperShriekFunctor_iso_derivedTensorProduct` | at an arbitrary polynomial presentation, at module universe equal to the ring universe; the same statement at an arbitrary module universe is `Dualizing.PolynomialPresentation.upperShriekFunctor_iso_derivedTensorProduct` |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/UpperShriek/DerivedTensorUnconditional.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `Dualizing.PolynomialPresentation.isPerfectModule_of_flat_of_finitePresentation`, `Dualizing.PolynomialPresentation.nonempty_upperShriekFunctor_iso_derivedTensorProduct_of_lci`, `Dualizing.PolynomialPresentation.nonempty_upperShriekFunctor_iso_derivedTensorProduct_of_perfect`, `Dualizing.PolynomialPresentation.tensorFormula`, `Dualizing.nonempty_upperShriekFunctor_iso_derivedExtensionScalars_of_bijective`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
