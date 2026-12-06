# Local lifting of sections by homogeneous fractions

Module `StacksFrontier.AlgebraicGeometry.TwistBaseChange.Sections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let ψ : 𝒜 →+*ᵍ ℬ be a map of ℕ-graded rings and `mapHom` the induced morphism from its domain of definition U(ψ) ⊆ Proj ℬ to Proj 𝒜. `indexMap` reads a point of Proj ℬ lying over an open U of Proj 𝒜 as a point of U.

`FractionLift 𝒜 ℬ ψ` is the condition that at every point y of U(ψ), for b in the degree-K piece of the m-th twist of ℬ and s ∈ ℬ K not in the prime of y, there are β in the degree-K piece of the m-th twist of 𝒜 and c ∈ 𝒜 K with ψ(c) not in the prime of y and s · ψ(β) = ψ(c) · b.

`exists_fractionSection_eq`: if `FractionLift` holds and `mapHom` is inducing, then for a section t of the n-th twist on Proj ℬ over the image of `mapHom⁻¹(U)` and a point y over U, there is an open V ⊆ U containing the image of y and a section of the n-th twist on Proj 𝒜 over V whose fibre comparison agrees with t at every point over V. The proof chooses a local fraction representative of t, lifts it, and shrinks to the open where the lifted denominator does not vanish; the cross-multiplication identity gives the equality.

No localization hypothesis on ψ appears here. The module docstring also announces injectivity on sections and that a localization away from a degree-zero element satisfies `FractionLift`; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TwistBaseChange/Sections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 3 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.TwistBaseChange.fractionLift_of_isLocalizationAway`, `Stacks.AlgebraicGeometry.TwistBaseChange.injective_twistSection`, `Stacks.AlgebraicGeometry.TwistBaseChange.surjective_indexMap`, `Stacks.AlgebraicGeometry.TwistBaseChange.twistSection_val'`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
