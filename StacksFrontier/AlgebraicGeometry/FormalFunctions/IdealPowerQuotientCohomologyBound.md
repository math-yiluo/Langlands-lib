# Uniform bounds for ideal-power quotient cohomology

Module `StacksFrontier.AlgebraicGeometry.FormalFunctions.IdealPowerQuotientCohomologyBound`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X → Spec A`, `F` an `𝒪_X`-module, `Fₙ = (I·𝒪_X)ⁿF` for an ideal `I ⊆ A`, and `Qₙ = F/Fₙ`. `cohomologyOverBase` restricts scalars on cohomology along `baseRingHom`, the structure map `A → Γ(X, 𝒪_X)`.

`exists_uniform_bound_cohomology_idealPowerQuotient` assumes two bounds in every degree `q`, with constants allowed to depend on `q` and on the bound. For all `k ≥ d`, the first requires that the image of `H^q(X, Fₖ) → H^q(X, F)` lie in `Iᵏ⁻ᵈH^q(X, F)`. The second requires the kernel of the map from `H^q(X, Fₖ)` to `H^q(X, F)` to agree with the kernel of the map to `H^q(X, Fₖ₋ᵈ)`. No properness, Noetherianity or coherence is assumed in addition to these bounds.

There is then one `c` such that for `n ≥ c` the kernel of `Hᵖ(X, F) → Hᵖ(X, Qₙ)` lies in `Iⁿ⁻ᶜHᵖ(X, F)`, and for `k ≥ n + c` the image from `Hᵖ(X, Qₖ)` in `Hᵖ(X, Qₙ)` is the image from `Hᵖ(X, F)`. In particular the quotient-cohomology system is Mittag-Leffler. The proof takes the maximum of the image constant at `p` and kernel constant at `p + 1`: exactness gives the first conclusion, and naturality forces the transition image to lie in the kernel of the degree-`p` connecting map. Every class from `Hᵖ(X, F)` factors through each `Hᵖ(X, Qₖ)`, giving the reverse inclusion.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalFunctions/IdealPowerQuotientCohomologyBound.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
