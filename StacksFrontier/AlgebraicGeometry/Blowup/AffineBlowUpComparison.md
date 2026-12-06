# The affine and ideal-sheaf blowups agree over the base

Module `StacksFrontier.AlgebraicGeometry.Blowup.AffineBlowUpComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an ideal `K` of a commutative ring `R`, `nonempty_over_iso_blowUpToBase` gives an isomorphism over `Spec R` between the affine blowup `toSpec K : Proj R[Kt] ⟶ Spec R` and `AlgebraicGeometry.blowUpToBase` of the ideal sheaf `ofIdealTop` attached to the image of `K` in `Γ(Spec R, ⊤)` under `ΓSpecIso`. `ideal_ofIdealTop_top` says that, on an affine scheme `X`, the global sections of the ideal sheaf `ofIdealTop L` attached to an ideal `L` of `Γ(X, ⊤)` form `L`.

In the proof, the chart of `Stacks.Blowup.blowUp` over the affine open `⊤` is an isomorphism, being a pullback of the isomorphism `⊤.ι`, and lies over `Spec R` as the affine blowup of the global ideal. The Rees algebras of that ideal and of `K` are identified along `Γ(Spec R, ⊤) ≅ R`, and `blowUpOverIso` passes from `Stacks.Blowup.blowUp` to `AlgebraicGeometry.blowUp`. No finite-generation hypothesis is needed.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/AffineBlowUpComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
