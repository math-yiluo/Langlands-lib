# Epimorphic comparison maps on twists

Module `StacksFrontier.AlgebraicGeometry.ProjTwistEpi.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a graded homomorphism ψ between ℕ-graded commutative rings in one universe, surjectivity on every sufficiently high homogeneous component makes the comparison on each integer twist an epimorphism of sheaves of modules on the domain U(ψ).

The definition `fractionSection` makes a section of 𝒪(n) from a fraction β/c with c of degree K and β in the K-th piece of the n-shifted grading, on an open V such that c lies in the homogeneous prime of no point of V. The theorem `exists_fractionSection_eq` lifts a target section on a neighborhood of the image of any point of U(ψ), assuming eventual degreewise surjectivity and the inducing-map hypothesis `hind`. The theorem `isLocallySurjective_twistPushforwardMap` adds the closed-image hypothesis `hrange` to get local surjectivity of the adjoint comparison.

The theorems `epi_twistMap_of_eventually_surjective` and `epi_projMapData_twistMap_of_eventually_surjective` prove the epimorphism for the canonical map on twists and for its bundled form. Their only extra hypothesis on ψ is eventual degreewise surjectivity.

Locally, the proof multiplies both terms of a fraction by a large power of a positive-degree element outside the prime, then lifts the numerator and denominator separately. That the induced morphism is a closed immersion (proved in another file under the same surjectivity hypothesis) supplies `hind` and `hrange`, allowing the zero lift off the image. Local surjectivity gives an epimorphism for the adjoint comparison, which transfers to the pullback comparison by faithfulness of pushforward.

The tagged theorem is the first half of part (3) of Stacks Project Tag 01N0. The file also cites Tag 01MY and Tag 01N1.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01N0](https://stacks.math.columbia.edu/tag/01N0) | `epi_projMapData_twistMap_of_eventually_surjective` | part (3), first half: θ : r_ψ^* 𝒪(n) ⟶ 𝒪(n) is surjective for every n when A_d → B_d is surjective for all d ≫ 0 |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjTwistEpi/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
