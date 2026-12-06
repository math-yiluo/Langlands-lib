# Additivity of the cohomological Euler characteristic

Module `StacksFrontier.AlgebraicGeometry.EulerCharAdditivity.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a long exact sequence 0 → A₀ → B₀ → C₀ → A₁ → ⋯ of finite-dimensional vector spaces whose dimensions eventually vanish, `Module.finsum_alternating_finrank_add_of_exact` gives χ(B) = χ(A) + χ(C). Rank-nullity writes each dimension as the sum of the adjacent image dimensions; consecutive terms cancel and both boundary contributions vanish.

For f : X ⟶ Spec k with k a field, `cohomologyOverFieldMap` gives the map on right-derived global sections with scalars restricted to k. It is functorial (`cohomologyOverFieldMap_id`, `cohomologyOverFieldMap_comp`). From a short exact sequence of module sheaves, with no hypothesis on f or on the modules, `exists_cohomologyOverField_longExactSequence` gives connecting maps, existentially quantified, from the right-derived δ-functor of global sections, and exactness, stated as `Function.Exact`, survives restriction of scalars. The theorem `finsum_alternating_finrank_cohomologyOverField_add_of_shortExact` applies the vector-space identity when all three cohomologies are finite-dimensional and vanish above a common bound; these are hypotheses. In degree zero `cohomologyOverFieldZeroIsoSections` identifies cohomology with global sections as a k-module, so `finrank_cohomologyOverField_zero_unit_eq_finrank_globalSections` identifies the dimension of the structure sheaf’s zeroth cohomology with that of its global functions. `cohomologyOverFieldZeroEquivSections` is the same identification as a bijection of types, and `cohomologyOverFieldZeroEquivSections_cohomologyOverFieldMap` says it intertwines the map in degree zero with the map on global sections.

At the end of the file `cohomologyOverFieldMap` is made irreducible. The statement of Tag 08AA with finite dimensionality and vanishing as hypotheses, which the module docstring announces, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/EulerCharAdditivity/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 18 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.eulerCharacteristic_add_of_shortExact_of_finiteDimensional_of_isZero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
