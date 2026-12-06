# Comparing derived sections on an affine open and its spectrum

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.AffineSectionsComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let U be an affine open of X. `restrictFromSpecGlobalSectionsIso` identifies the underived sections over U with global sections after restricting along Spec Γ(X,U) → X. The comparison keeps the scalars given by Γ(X,U). The derived version `derivedSectionsSpecIso` is a natural isomorphism on the unbounded derived category, with no quasi-coherence condition on the input. The proof identifies the corresponding underived composite functors and uses K-injective complexes to verify that the derived comparison is the required right-derived functor. The file proves K-injectivity preservation for the relevant restrictions and for pushforward along an open immersion using its exact left adjoint.

`derivedSectionsPseudoCoherentComparison'` applies the comparison to a locally finite type f : X → S and E with quasi-coherent cohomology, at any integer m. It gives the equivalence of Tag 09VF between relative m-pseudo-coherence, relative m-pseudo-coherence of RΓ(U, E) over Γ(S, V) on the members of some affine open covers, and the same on every compatible pair of affine opens U ⊆ f⁻¹(V). The proof is `derivedSectionsPseudoCoherentComparison'_of_derivedSectionsSpec`, from an imported file, with its hypothesis discharged by `nonempty_iso_derivedSectionsSpec`, the objectwise form of `derivedSectionsSpecIso`.

The module docstring also announces, as separate results, the affine presentation hypothesis of Tag 09VF and a lemma pinning down `derivedSectionsSpecIso` through its unit; neither is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09VF](https://stacks.math.columbia.edu/tag/09VF) | `derivedSectionsPseudoCoherentComparison'` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/AffineSectionsComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 16 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.IsAffineOpen.derivedSectionsSpecUnit_comp_derivedSectionsSpecIso_hom`, `AlgebraicGeometry.affineDerivedSectionsPresentation`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
