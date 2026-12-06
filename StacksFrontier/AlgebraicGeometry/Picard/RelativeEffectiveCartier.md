# Relative effective Cartier divisors

Module `StacksFrontier.AlgebraicGeometry.Picard.RelativeEffectiveCartier`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism `f : X → S` and quasi-coherent ideal-sheaf data I defining a closed subscheme `i : D ↪ X`, `Stacks.Divisors.IsRelativeEffectiveCartierDivisor` requires I to be an effective Cartier divisor on X and `f ∘ i : D → S` to be flat. The first condition uses `Stacks.Divisors.IsEffectiveCartierDivisor`; the flatness is of the divisor over the base, not of its inclusion in X. This is the defining predicate, not a base-change theorem.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [062T](https://stacks.math.columbia.edu/tag/062T) | `IsRelativeEffectiveCartierDivisor` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Picard/RelativeEffectiveCartier.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
