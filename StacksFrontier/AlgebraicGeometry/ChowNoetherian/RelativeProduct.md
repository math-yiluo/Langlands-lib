# A common projective envelope for finitely many immersions

Module `StacksFrontier.AlgebraicGeometry.ChowNoetherian.RelativeProduct`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a base S, `HasSegreEmbedding S` assumes that the fibre product over S of any two projective spaces over S admits a closed immersion over S into some projective space over S; the target dimension is not prescribed. Given this assumption, a morphism f : X → S and a nonempty list of immersions jᵢ : X → ℙ^{nᵢ}_S over S, `exists_chartEnvelope` gives a scheme P over S with a closed immersion over S into a projective space over S, and an immersion a : X → P over S. For each index on the list there is an S-morphism rᵢ : P → ℙ^{nᵢ}_S with rᵢ ∘ a = jᵢ. The statement does not require rᵢ to be surjective.

The proof is by induction on the nonempty list, taking the projective space itself in the singleton case. For an additional chart, take the fibre product over S of its projective space with the previous envelope; the morphism into it induced by the immersions is an immersion, and the fibre product closed-immerses, as a base change of the previous closed immersion, into a fibre product of two projective spaces, which embeds by the Segre assumption. `exists_chartEnvelope_of_finite` gives the same conclusion for a finite nonempty index type, by enumerating it. This is an envelope construction conditional on Segre embeddings, not a proof of their existence.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ChowNoetherian/RelativeProduct.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
