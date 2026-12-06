# Perfectness does not depend on the representing complex

Module `StacksFrontier.Topology.Sheaves.Cohomology.PerfectComplexes.RepresentativeIndependence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space whose space, rings and modules share one universe u, and D(𝒪_X) any model of the derived category (`HasDerivedCategory` in a universe d). An object K is perfect (`IsPerfect K`) when some complex representing it is a perfect complex. `isPerfectComplex_of_isPerfect_representation` (Tag 08CN) proves that then every complex F with Q(F) ≅ K is a perfect complex. The proof turns the isomorphism Q(E) ≅ Q(F), for the perfect representative E, into a roof E → G ← F of quasi-isomorphisms, and uses that perfectness of complexes is invariant under such roofs, a result of an imported file; no derived category of an open subspace occurs. The module docstring also cites Tag 08CM.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08CN](https://stacks.math.columbia.edu/tag/08CN) | `isPerfectComplex_of_isPerfect_representation` | representative_independence |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/RepresentativeIndependence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
