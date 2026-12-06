# Dimension of a nonempty effective Cartier divisor

Module `StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.DimensionEquality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X → S` be locally of finite type in a Chow situation, X integral, and `D ⊂ X` a nonempty effective Cartier divisor. By `schemeDeltaDimension_subscheme_of_isEffectiveCartierDivisor` its `δ`-dimension is `dim_δ(X) − 1`: every irreducible component of D has that value and the supremum is over a nonempty set. If S is Jacobson with `δ = 0` at closed points and `dim_δ(X) = d + 1` with d ∈ ℕ, `topologicalKrullDim_subscheme_eq_of_isEffectiveCartierDivisor` gives `dim D = d`, combining the `δ`-dimension upper bound with the lower bound at a generic point of a component. The lower bound uses `toNat_relativeDimension_le_topologicalKrullDim_of_mem`: under the same hypotheses on S, the relative dimension at a point, truncated to a natural number, bounds from below the topological dimension of any closed set containing the point, by passing to the reduced closure of that point.

Over a field, `topologicalKrullDim_subscheme_eq_of_isEffectiveCartierDivisor_field` uses the ambient topological dimension `dim X = d + 1`. The theorem `topologicalKrullDim_zeroScheme_eq_of_ne_zero` applies this to the nonempty zero scheme of a nonzero section of an invertible module, since it is an effective Cartier divisor on integral X.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/EffectiveCartier/DimensionEquality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
