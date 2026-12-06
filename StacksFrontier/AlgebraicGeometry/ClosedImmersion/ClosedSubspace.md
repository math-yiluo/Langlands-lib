# Closed subspace data and uniqueness of factorization

Module `StacksFrontier.AlgebraicGeometry.ClosedImmersion.ClosedSubspace`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a locally ringed space X and a monomorphism `j : J ⟶ 𝒪_X` of sheaves of modules, `quotientSupport` is the set of points at which no local section of J has a unit germ in the structure stalk, that is, the support of 𝒪_X / J. `ClosedSubspaceData` packages a locally ringed space D with an inclusion i : D → X that is a closed immersion with image `quotientSupport`, an isomorphism of J with the ideal sheaf of i, and an isomorphism of the cokernel of j with i_*𝒪_D; these isomorphisms commute with the inclusion into 𝒪_X and with the quotient maps. The instance `ClosedSubspaceData.instIsClosedImmersion` records that i is a closed immersion.

`subsingleton_factorizations_closedSubspace` (the uniqueness half of Stacks 01HP): a morphism of locally ringed spaces into X has at most one factorization through i, because a closed immersion is a monomorphism. The data D are a hypothesis: their existence for a locally generated ideal sheaf (Stacks 01HN) and the existence half of 01HP are not proved here.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01HP](https://stacks.math.columbia.edu/tag/01HP) | `subsingleton_factorizations_closedSubspace` | uniqueness |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ClosedImmersion/ClosedSubspace.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 14 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.ClosedImmersion.mem_quotientSupport_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
