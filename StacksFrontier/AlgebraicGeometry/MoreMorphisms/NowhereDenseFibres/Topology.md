# Generic points and dimensions of irreducible closed subsets

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.NowhereDenseFibres.Topology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

## Main results

- `exists_mem_genericPoints_of_not_isNowhereDense` says that a closed subset with nonempty interior in a `QuasiSober` space contains a generic point of an irreducible component. A component through an interior point has its generic point in the interior by specialization. `IsGenericPoint.mem_of_isOpen_of_dense` puts a generic point of the whole space in every dense open.
- `topologicalKrullDim_coe_eq_height` identifies the dimension of an irreducible closed subset with its height in the ambient poset of irreducible closed subsets. The proof compares the two posets by order embeddings between the irreducible closed subsets of the subspace and the lower interval below that subset. `topologicalKrullDim_coe_lt_coe_of_lt` gives strict increase under strict inclusion when the smaller subset has finite dimension.
- `Homeomorph.isNowhereDense_preimage_iff` transports nowhere density along a homeomorphism, which commutes with closure and interior. `isNowhereDense_of_isClosed_ne_univ_subtype` says that a proper closed subset of an irreducible subspace is nowhere dense there: otherwise its interior and its complement would be disjoint nonempty opens.
- `le_ncard_irreducibleComponents_of_isClosed_cover`: if n closed subsets cover a Noetherian space and each contains a point in none of the others, there are at least n irreducible components. A component through each such point lies in one of the closed sets by irreducibility and finiteness of the cover. The point forces it to lie in its own set, and hence the chosen components are distinct.

These lemmas are used in Tags 054X and 0554.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/NowhereDenseFibres/Topology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
