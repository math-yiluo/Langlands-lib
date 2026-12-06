# Identifying a closed immersion with its closed subspace

Module `StacksFrontier.AlgebraicGeometry.Schemes.ClosedImmersions.IsomorphismOfClosedSubspaces`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A closed immersion of locally ringed spaces identifies its source with the closed subspace cut out by its kernel ideal sheaf. This identification is unique over the target.

`existsUnique_iso_closedSubspace` takes `f : X ⟶ Y` with a closed immersion on the underlying sheafed spaces. It constructs the closed subspace from `idealSheaf f.toShHom` with its kernel inclusion and the local generator data provided by the closed-immersion hypothesis. The conclusion is a unique isomorphism from `X` to that subspace whose composite with its inclusion is `f`.

The factorization criterion gives a map to the closed subspace because the canonical ideal map for the kernel vanishes. The two pushforward structure sheaves are identified, compatibly with their maps from `𝒪_Y`, as cokernels of the kernel inclusion. This makes the factorization an isomorphism on sections over the subspace's opens. The underlying map is a closed embedding, and a point outside its range would lie in an open whose section ring is zero, contradicting nontriviality of the stalk at that point. The resulting homeomorphism and sheaf isomorphism give the claimed isomorphism of locally ringed spaces. Uniqueness uses uniqueness of factorization through the closed subspace inclusion.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01HO](https://stacks.math.columbia.edu/tag/01HO) | `existsUnique_iso_closedSubspace` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Schemes/ClosedImmersions/IsomorphismOfClosedSubspaces.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
