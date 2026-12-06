# Associated points of a scheme module

Module `StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an 𝒪_X-module F on a scheme X, `IsAssociatedPoint` says that x ∈ X is associated to F when the maximal ideal of 𝒪_{X,x} is an associated prime of the 𝒪_{X,x}-module F_x, in the sense of the library's `IsAssociatedPrimeStacks` (a prime equal to the annihilator of one element), not Mathlib's `IsAssociatedPrime`. `associatedPoints` is the set Ass(F) of those points; `mem_associatedPoints_iff` unfolds membership to the local predicate. The definitions require neither coherence of F nor Noetherianity of X. The module docstring also announces Ass(X) and characterizations of associated points through the stalk; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02OJ](https://stacks.math.columbia.edu/tag/02OJ) | `IsAssociatedPoint` | part (1) |
| [02OJ](https://stacks.math.columbia.edu/tag/02OJ) | `associatedPoints` | part (2) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/AssociatedPoints.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 3 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.Divisors.IsAssociatedPoint.nontrivial`, `Stacks.Divisors.isAssociatedPoint_iff`, `Stacks.Divisors.isAssociatedPoint_iff_annihilator_span_eq`, `Stacks.Divisors.isAssociatedPoint_iff_forall_smul_eq_zero_iff`, `Stacks.Divisors.isAssociatedPoint_iff_mem_assStacks`, `Stacks.Divisors.mem_schemeAssociatedPoints_iff`, `Stacks.Divisors.schemeAssociatedPoints`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
