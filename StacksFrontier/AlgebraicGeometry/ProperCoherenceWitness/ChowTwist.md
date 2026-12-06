# A Chow twist with coherent higher direct images

Module `StacksFrontier.AlgebraicGeometry.ProperCoherenceWitness.ChowTwist`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

By `exists_isRelativelyAmple_of_isProjectiveMorphism`, an H-projective morphism (`IsProjectiveMorphism`) to an affine scheme has a relatively ample invertible module, the pullback of the hyperplane sheaf along the closed immersion into ℙⁿ_S presenting it.

For a proper f : X → S with S affine locally Noetherian and any closed subscheme Z of X, `exists_chowTwist_forall_isCoherent` takes the relative ample vanishing assertion over affine bases as input. It produces a surjective morphism π : Y → Z, an isomorphism over a dense open, and an invertible coherent module M on Y. Its pushforward to Z is coherent and the composite pushforward to X has coherent higher direct images along f in every degree.

Chow’s lemma supplies such a π that is proper and H-projective, with H-projective composite Y → S. A relatively ample bundle for the composite is relatively ample for π, and a sufficiently high power is acyclic for π by the vanishing input. Projective coherence and the collapsed derived-composition comparison then give the stated coherence. The affine-base vanishing assumption is not discharged by this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProperCoherenceWitness/ChowTwist.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
