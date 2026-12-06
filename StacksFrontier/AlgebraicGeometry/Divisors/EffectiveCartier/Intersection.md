# Regular generators of a principal ideal

Module `StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.Intersection`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a commutative ring and `f, g ∈ A`. If `(f) = (g)` and g is regular in the sense of `IsRegular`, then `AlgebraicGeometry.isRegular_of_span_singleton_eq` proves that f is regular. Indeed `g ∈ (f)`, so `g = cf` for some c; regularity of the product implies regularity of its right factor. The module docstring announces that the sum of two effective Cartier divisors whose intersection is an effective Cartier divisor on one of them is their scheme-theoretic union, together with its ring-theoretic step; neither result is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/EffectiveCartier/Intersection.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_affineOpen_ideal_mul_eq_inf`, `AlgebraicGeometry.exists_affineOpen_ideal_mul_eq_inf_of_notMem_support`, `AlgebraicGeometry.ideal_eq_span_map_of_le`, `AlgebraicGeometry.mul_eq_inf_of_comap_isEffectiveCartierDivisor`, `Ideal.span_singleton_inf_span_singleton_of_isSMulRegular_quotient`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
