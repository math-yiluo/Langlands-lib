# Dimension of the quotient by the square of the maximal ideal

Module `StacksFrontier.RingTheory.LocalRing.MaximalIdealSqQuotient`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a commutative local k-algebra for a field k, with maximal ideal `𝔪` and residue field `κ`. In `Stacks.LocalRing.MaximalIdealSq`, `toResidueField` is the surjective reduction `R/𝔪² → κ`, and `cotangentToQuotSq` is the injective k-linear map `𝔪/𝔪² → R/𝔪²`. Its range is the kernel of reduction (`range_cotangentToQuotSq`, `cotangentSpaceEquivKer`), because a representative reduces to zero exactly when it belongs to `𝔪`.

If R is Noetherian and `κ` is finite over k, the cotangent space is finite dimensional over k. Exactness gives finiteness of the middle term and then `dim_k(R/𝔪²) = dim_k(𝔪/𝔪²) + [κ : k]` by rank–nullity (`finrank_quotient_maximalIdeal_sq`).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalRing/MaximalIdealSqQuotient.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
