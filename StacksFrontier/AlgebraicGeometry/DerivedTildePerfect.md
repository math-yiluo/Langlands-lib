# Perfect complexes and affine sheafification

Module `StacksFrontier.AlgebraicGeometry.DerivedTildePerfect`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring `R` and an object of `D(R)`, `isPerfect_tilde_iff` (Tag 08EB) says that its derived associated sheaf on `Spec R` is perfect exactly when the original object is perfect. `isPerfect_tildeComplex_iff` states this for a complex. Both, like `isPseudoCoherent_mapDerivedCategory_tilde_iff` below, are taken at the standard models `HasDerivedCategory.standard`; `isPerfect_tilde_iff_of_model` transports the statement to an arbitrary pair of models of D(R) and D(𝒪_{Spec R}), both perfectness predicates being conditions on a representing complex.

The proof uses the criterion by pseudo-coherence and finite Tor dimension on both sides. `isPseudoCoherent_mapDerivedCategory_tilde_iff` transfers pseudo-coherence through affine sheafification. Affineness equates local finite Tor dimension with finite Tor dimension, and the affine Tor-amplitude comparison transports that condition to the ring side. The resulting two conditions characterize perfectness there.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08EB](https://stacks.math.columbia.edu/tag/08EB) | `isPerfect_tilde_iff` |  |
| [08EB](https://stacks.math.columbia.edu/tag/08EB) | `isPerfect_tilde_iff_of_model` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/DerivedTildePerfect.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
