# The dimension count for a standard smooth presentation

Module `StacksFrontier.RingTheory.Smooth.StandardSmoothProperties`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Two results on a submersive presentation with finitely many variables `ι` and relations `σ`.

- `Algebra.SubmersivePresentation.ringKrullDim_add_natCard_eq`: a nontrivial algebra `T` over a field `K` with such a presentation satisfies `dim T + #σ = #ι` (Krull dimension, in `WithBot ℕ∞`).
- `Algebra.SubmersivePresentation.isRelativeGlobalCompleteIntersection`: the underlying presentation of a submersive presentation `P` of an `R`-algebra `S` is a relative global complete intersection; this is the first result for the base change of `P` to each residue field `κ(p)`.

For the first, the presentation gives a basis of `Ω_{T/K}` with `#ι − #σ` elements; `T` is smooth at every prime, so by Lemma 00TT the local dimension of `Spec T` at each point is that rank, and the Krull dimension is the supremum of the local dimensions.

The module docstring also announces smoothness, freeness of `Ω_{S/R}` and of `I/I²`, and stability of standard smoothness under localization and base change; the file proves none of these.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Smooth/StandardSmoothProperties.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 2 are kept. The 3 left out are not needed by the results for which the extract is made: `Algebra.IsStandardSmooth.isRelativeGlobalCompleteIntersection`, `Algebra.IsStandardSmooth.localizationAway_of_isUnit`, `Algebra.SubmersivePresentation.smooth_and_free_and_isStandardSmooth_and_isRelativeGlobalCompleteIntersection`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
