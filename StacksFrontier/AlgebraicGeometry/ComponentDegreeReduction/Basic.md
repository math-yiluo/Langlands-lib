# Coherence of a finite locally free module of fixed rank

Module `StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a locally Noetherian scheme, `isCoherent_of_isFiniteLocallyFreeOfRank` proves that a finite locally free module of a specified rank is coherent. Forgetting the rank gives finite local freeness, and the coherence criterion of Tag 01XZ applies. The result does not need the scheme to be a curve or require any properness assumption. The module docstring describes the reduction of Tag 0AYW to irreducible components (Noetherianness of proper schemes, degree identities); none of those results is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ComponentDegreeReduction/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 1 are kept. The 6 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.curveDegree_eq_add_of_extension_pushforward_unit_of_shortExact_pair`, `AlgebraicGeometry.curveDegree_eq_curveDegree_irreducibleComponent`, `AlgebraicGeometry.eulerCharacteristic_tensorSheaf_sub_eq_curveDegree_of_pushforward_unit`, `AlgebraicGeometry.finite_irreducibleComponents_of_isProper`, `AlgebraicGeometry.isNoetherian_of_isProper`, `AlgebraicGeometry.topologicalKrullDim_irreducibleComponent_le`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 3 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
