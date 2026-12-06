# Affine derived internal Hom with pseudo-coherent source

Module `StacksFrontier.AlgebraicGeometry.Duality.DerivedTilde.AffinePseudoCoherentDerivedHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a commutative ring and K, L ∈ D(R) with K pseudo-coherent and L bounded below; the derived categories are those of the model `HasDerivedCategory.standard`, a local instance of the file. `affinePseudoCoherentDerivedSheafHomIso` constructs an isomorphism

R𝓗om_{𝒪_{Spec R}}(K̃, L̃) ≅ (RHom_R(K, L))~

in D(𝒪_{Spec R}), with the derived internal Hom `Stacks.SheafOfModules.derivedSheafHom` and the derived Hom `StacksDraft.DerivedHom.derivedHomAdjunction` of R-modules. Choose a bounded-above representative of K with finite free terms and a bounded-below K-injective representative of L. Ordinary Hom complexes compute the two sides on these representatives: bounded-above projectivity gives the module comparison, and the bounded-above strictly perfect term condition against the bounded-below target gives the sheaf comparison. The affine degreewise internal Hom identifications assemble into a complex isomorphism and are transported back along the representative isomorphisms. The file gives the isomorphism for each pair of objects only: the naturality in K and L and the identification with the canonical comparison map, which the module docstring and the docstring of the declaration announce, are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A6H](https://stacks.math.columbia.edu/tag/0A6H) | `affinePseudoCoherentDerivedSheafHomIso` | (3)(a) K pseudo-coherent and L bounded below |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/AffinePseudoCoherentDerivedHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 64 declarations of the source file 43 are kept. The 21 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
