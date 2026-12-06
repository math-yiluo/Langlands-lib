# Quadratic relations and their blowup chart equations

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.QuadraticForm`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`IsLocalRing.gradedPiece A n` is 𝔪ⁿ/𝔪ⁿ⁺¹, the quotient of 𝔪ⁿ by 𝔪 • 𝔪ⁿ, with its quotient map `IsLocalRing.gradedPieceMk` (an element dies exactly when it lies in 𝔪ⁿ⁺¹, `IsLocalRing.gradedPieceMk_eq_zero_iff`); it carries a residue-field vector space structure, finite-dimensional for A Noetherian. The first piece has the cotangent dimension (`IsLocalRing.finrank_gradedPiece_one`), and if the maximal ideal is finitely generated, a cotangent basis lifts to generators by Nakayama's lemma (`exists_span_eq_maximalIdeal_of_finrank_cotangentSpace`).

In a Noetherian local ring, if the second graded piece has dimension less than six, the six quadratic products of three elements of the maximal ideal are linearly dependent. `exists_quadraticRelation` turns this into an upper triangular quadratic relation, with a coefficient on or above the diagonal a unit, whose value belongs to 𝔪³. When the three elements generate the ideal, `exists_quadraticRelation_cubicExpansion` expands the value as a combination of cubic products (via `span_pow_three_eq_span_triples` and `exists_triple_expansion`). `chart_relation` gives the chart equation Σ aᵢⱼyᵢyⱼ = x₁ · Σ aᵢⱼₖyᵢyⱼyₖ for any ring map and family yᵢ with f(x₁)yᵢ = f(xᵢ) and f(x₁) left regular, by cancelling f(x₁)²; `affineBlowupAlgebra_chart_relation` applies it in the affine blowup algebra A[𝔪/x₁] with the fractions `chartFraction`.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 4.3.13 | `gradedPiece` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalDoublePoints/QuadraticForm.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
