# Compact objects and perfect complexes on a quasi-compact quasi-separated scheme

Module `StacksFrontier.AlgebraicGeometry.Duality.CompactGeneration.CompactPerfect`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a quasi-compact quasi-separated scheme, with any model of D(𝒪_X). The theorems `Stacks.Duality.isPerfect_of_isCompactObject` and `Stacks.Duality.isCompactObject_of_isPerfect` show that an object of D_QCoh(𝒪_X) is compact exactly when it is perfect, the two directions of [Stacks, Tag 09M1]. Compactness uses coproducts with index types in the universe of the scheme.

For the first direction, derived restriction to affine charts preserves compactness, and the affine comparison gives a strictly perfect representative there: a bounded complex of finite projective modules read as sheaves. The predicate `HasStrictModel` expresses the local comparison by a roof of quasi-isomorphisms. Its restriction and composition lemmas let such models test perfectness locally. The file also proves that restriction along an open immersion preserves perfectness (`isPerfect_derivedRestrict`).

For the converse, the affine case reduces to compactness of a strictly perfect complex over the affine ring. A finite affine cover gives the global result, using the compactness criterion for restriction to the pieces of a two-open cover. The comparison between models of the derived category transports both compactness and perfectness, so the conclusions are not confined to the locally small model used in the cover argument.

The module docstring also lists the combined equivalence, boundedness and pseudo-coherence of compact objects, and the locality of perfectness; these are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/CompactGeneration/CompactPerfect.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 35 declarations of the source file 25 are kept. The 10 left out are not needed by the results for which the extract is made: `Stacks.Duality.CompactPerfect.HasStrictModel.to_comp`, `Stacks.Duality.CompactPerfect.exists_bounds_of_hasStrictModel`, `Stacks.Duality.CompactPerfect.exists_bounds_restrictComplex_of_hasStrictModel`, `Stacks.Duality.CompactPerfect.isPerfectComplex_of_forall_isPerfectComplex_restrictComplex`, `Stacks.Duality.CompactPerfect.isPerfect_of_isPerfect_derivedRestrict`, `Stacks.Duality.exists_bounds_of_isCompactObject`, `Stacks.Duality.isBoundedBelow_of_isCompactObject`, `Stacks.Duality.isBounded_of_isCompactObject`, `Stacks.Duality.isCompactObject_iff_isPerfect`, `Stacks.Duality.isPseudoCoherent_of_isCompactObject`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
