# Pseudo-coherence of the pushforward of a strictly perfect complex

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.PushforwardStrictlyPerfect`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let i : Z ⟶ X be any morphism of ringed spaces such that i_*𝒪_Z, placed in degree zero, is k-pseudo-coherent for every k (this degreewise form is weaker than `IsPseudoCoherent` and is the one that survives restriction to opens). No closed-embedding hypothesis is needed.

- `CategoryTheory.exists_iso_biprod_of_retract`: in an abelian category a retract A of F is a biproduct factor, F ≅ A ⊞ B (B the cokernel of the inclusion).
- `isZero_homology_singleFunctor_of_ne`: a module placed in degree j has no cohomology outside degree j.
- `isPseudoCoherentFrom_singleFunctor_of_retract_biproduct`: a retract of G^{⊕n} placed in degree j is m-pseudo-coherent as soon as G placed in degree j is; the proof splits the retract off and applies the direct-summand criterion (Stacks 064X) with the global degree bound j.
- `isPseudoCoherentFrom_singleFunctor_of_isPseudoCoherent`: a module that is k-pseudo-coherent in degree zero for every k is m-pseudo-coherent in any degree j.
- `isPseudoCoherentFrom_singleFunctor_pushforward`: the pushforward of a direct summand of a finite free 𝒪_Z-module, placed in any degree, is m-pseudo-coherent, being a retract of (i_*𝒪_Z)^{⊕n}.
- `isPseudoCoherentFrom_Q_pushforward_isStrictlyPerfect`: the degreewise pushforward of a strictly perfect complex is m-pseudo-coherent for every m, since it is bounded and each term, in its own degree, is.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/PushforwardStrictlyPerfect.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
