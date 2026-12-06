# Perfectness of a derived object is local on the space

Module `StacksFrontier.Topology.Sheaves.Cohomology.PerfectComplexes.LocalPerfectness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space whose space, rings and modules share one universe u, and D(𝒪_X) any model of its derived category. Perfectness is `Stacks.Cohomology.PerfectComplexes.IsPerfect`.

`isPerfect_of_forall_isPerfectComplex_restrict`: if a complex E of 𝒪_X-modules is such that every point has an open neighbourhood U on which the restriction of E is a perfect complex, then Q(E) is perfect. The perfect complexes on the opens assemble into a perfect complex on X by a lemma of an imported file.

`isPerfect_of_local_isPerfect`: assume also models of the derived categories of all open subspaces (in a hom universe d' that may differ from that of D(𝒪_X)). If every point has an open neighbourhood U such that the image of K under the derived restriction functor is perfect in D(𝒪_U), then K is perfect. For a representative E of K, the restriction of E to U represents that image, so it is a perfect complex by `isPerfectComplex_of_isPerfect_representation` (Tag 08CN), and the first result applies.

The module docstring cites Tag 08CQ, whose proof uses this locality.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/LocalPerfectness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
