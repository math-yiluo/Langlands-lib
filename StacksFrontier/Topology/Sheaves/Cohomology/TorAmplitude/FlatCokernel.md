# The lowest cokernel of a flat complex of given Tor amplitude

Module `StacksFrontier.Topology.Sheaves.Cohomology.TorAmplitude.FlatCokernel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space whose space, structure sheaf and modules lie in one universe, with a derived category D(𝒪_X) of any hom universe.

## Main results

- `isFlat_cokernel_of_hasTorAmplitude` (Tag 08CH): let K be a complex of 𝒪_X-modules that is bounded above (`K.IsStrictlyLE n` for some n) and flat in every degree, and suppose its image in D(𝒪_X) has Tor amplitude in [a, b]. Then Coker(d^{a-1} : K^{a-1} → K^a) is a flat 𝒪_X-module, a module M being flat when G ↦ G ⊗ M is exact (`AlgebraicGeometry.SheafOfModules.IsFlat`).
- `exactAt_rowComplex_of_hasTorAmplitude`: if K is K-flat and its image has Tor amplitude in [a, b], then for every 𝒪_X-module F the termwise complex p ↦ K^p ⊗ F is exact in each degree i < a.
- `preservesMonomorphisms_tensor_cokernel`: in an abelian category C with an additive bifunctor T that is right exact in each variable, let S be a short complex such that T(S.X₂, –) and T(S.X₃, –) preserve finite limits and T(S, M) is exact for every M. Then T(Coker(S.g), –) preserves monomorphisms.
- `mono_cokernel_map_of_exact`: the diagram chase behind it. For morphisms of short complexes S₁ → S₂ → S₃ with zero composite, an exact middle column, S₃ exact, the first component of the second map epi and the third component f.τ₃ of the first map mono, take an epimorphism q₁ out of S₁.X₃ killing S₁.g and a map q₂ out of S₂.X₃ whose kernel is the image of S₂.g; then every φ with q₁ ≫ φ = f.τ₃ ≫ q₂ is a monomorphism.

## Proofs

The row-complex lemma identifies the total complex of K ⊗ F[0] with the termwise complex. Since K is K-flat, that total complex computes K ⊗^L F through `derTensor`, whose cohomology vanishes outside [a, b]. For Tag 08CH, K is K-flat because it is bounded above with flat terms (Tag 06YQ), so K^{a-2} ⊗ F → K^{a-1} ⊗ F → K^a ⊗ F is exact for every F, and tensoring with the flat K^{a-1} and K^a is exact. The abstract lemma then makes Coker(d^{a-1}) ⊗ – preserve monomorphisms, hence, being right exact, exact. The braiding `Stacks.SheafOfModules.Tensor.sheafTensorBraiding` turns this left tensoring into the right tensoring of the definition of flatness. The chase is done with refinements.

## Watch for

The row-complex lemma is stated only below a, not above b. The two abstract lemmas hold in any abelian category, for any bifunctor with the stated exactness properties.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08CH](https://stacks.math.columbia.edu/tag/08CH) | `isFlat_cokernel_of_hasTorAmplitude` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/TorAmplitude/FlatCokernel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
