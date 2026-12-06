# Descending Galois-invariant closed subsets

Module `StacksFrontier.AlgebraicGeometry.Variety.Geometric.GaloisInvariantClosed`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme X over a field k and a k-automorphism σ of K, `AlgebraicGeometry.galoisBaseChangeMap` is the induced self-map of X_K = X ×_{Spec k} Spec K; `galoisBaseChangeMap_fst` and `galoisBaseChangeMap_snd` give its projections. For an algebra A, `tensorGaloisAut` is the automorphism of A ⊗_k K acting by σ on the second factor, and `galoisBaseChangeMap_pullbackSpecIso` identifies the self-map of the base change of Spec A with its spectrum.

`exists_closed_subset_with_preimage_eq_of_galois_invariant` (Tag 038B): for a Galois extension K/k (not assumed finite), a closed subset of X_K whose preimage under every `galoisBaseChangeMap` is itself is the inverse image of a closed subset of X. This is a statement about closed subsets, without choosing a closed subscheme structure.

The projection is closed by integrality of the extension, so the candidate is the image of the invariant subset. The action is transitive along each fibre of the projection. On affine charts, the action is `tensorGaloisAut`. The invariant-ring and prime-orbit calculation there gives fibre transitivity, and the affine comparison carries it to the scheme. Invariance then means that the subset already contains every fibre it meets, proving that it equals the inverse image of its image.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [038B](https://stacks.math.columbia.edu/tag/038B) | `exists_closed_subset_with_preimage_eq_of_galois_invariant` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Geometric/GaloisInvariantClosed.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
