# Moving a complex on an open of an open back to one open of X

Module `StacksFrontier.Topology.Sheaves.Cohomology.PerfectComplexes.NestedRestriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space whose space, rings and modules share one universe u, U an open of X, V an open of the subspace U, and W the image of V in X. Modules on (X|_U)|_V and on X|_W are identified by the equivalence `nestedModulesEquivalence U V` of an imported file.

- `restrictModules_preservesHomology`: restriction to an open subspace preserves homology, since it preserves finite limits and finite colimits.
- `nestedComplex U V Q` is the complex on X|_W obtained from a complex Q on (X|_U)|_V by applying the equivalence termwise; `isStrictlyPerfect_nestedComplex` says that it is strictly perfect when Q is.
- `exists_quasiIso_nestedComplex`: for a complex C on X and a quasi-isomorphism β : Q → (C|_U)|_V, there is a quasi-isomorphism from `nestedComplex U V Q` to C|_W, namely the image of β followed by the comparison isomorphism `nestedComplexIso`.

The module docstring also lists a variant of the last result that is not in the file. It cites Tag 08CB.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/NestedRestriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 4 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSpace.exists_quasiIso_nestedComplex_restrictComplex`, `AlgebraicGeometry.RingedSpace.nestedComplex_X`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
