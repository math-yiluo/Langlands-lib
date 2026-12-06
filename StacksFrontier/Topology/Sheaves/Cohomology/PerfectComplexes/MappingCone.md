# Perfect complexes: locality and invariance under quasi-isomorphisms

Module `StacksFrontier.Topology.Sheaves.Cohomology.PerfectComplexes.MappingCone`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space whose space, rings and modules share one universe u. Perfectness is `AlgebraicGeometry.RingedSpace.IsPerfectComplex` (Tag 08CM): on the members of an open covering, the restrictions receive quasi-isomorphisms from strictly perfect complexes. Everything is stated for complexes, without a derived category, and quasi-isomorphisms are explicit hypotheses.

## Main results

- `quasiIso_left_of_homotopy_comp`: in an abelian category, if β ≫ φ is homotopic to ψ and φ, ψ are quasi-isomorphisms, so is β.
- `quasiIso_restrictComplexMap` and `quasiIso_restrictModulesOfLE_map`: restriction to an open subspace, and from an open U to a smaller open V, preserves quasi-isomorphisms.
- `IsPerfectComplex.exists_local` and `isPerfectComplex_of_forall_exists`: E is perfect if and only if every point has an open neighbourhood U and a quasi-isomorphism from a strictly perfect complex to E|_U.
- `exists_local_strictlyPerfect_quasiIso`: given quasi-isomorphisms α : P → A and f : K|_U → A of complexes on U with P strictly perfect, every point of U has an open neighbourhood W ⊆ U and a quasi-isomorphism from a strictly perfect complex to K|_W. The lift of α through f up to homotopy (Tag 08C8, `exists_local_lift_homotopy_of_le`) is a quasi-isomorphism by the first lemma.
- `IsPerfectComplex.of_quasiIso` and `isPerfectComplex_iff_of_quasiIso`: for a quasi-isomorphism E → F, E is perfect if and only if F is. `isPerfectComplex_iff_of_quasiIsoRoof`: the same for a roof E → G ← F of quasi-isomorphisms (`CochainComplex.QuasiIsoRoof`).
- `isPerfectComplex_of_local_roofs`: a complex joined near every point by a roof of quasi-isomorphisms to a strictly perfect complex is perfect; this is the local criterion of Tag 08CN in a form without derived categories.
- `isPerfectComplex_of_forall_isPerfectComplex_restrict`: a complex whose restrictions to the members of an open covering are perfect complexes is perfect, through the identification of an open of an open subspace with its image in X.

## Watch for

The module docstring also announces that the mapping cone of a morphism of perfect complexes is perfect (Tag 08CR) and that restriction carries roofs to roofs; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/MappingCone.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 12 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSpace.exists_restricted_quasiIso`, `AlgebraicGeometry.RingedSpace.isPerfectComplex_mappingCone`, `CategoryTheory.quasiIso_mapOfHomotopy`, `CochainComplex.QuasiIsoRoof.restrict`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
