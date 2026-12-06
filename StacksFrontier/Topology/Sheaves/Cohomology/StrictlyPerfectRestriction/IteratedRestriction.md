# Restriction of strictly perfect complexes to an open subspace

Module `StacksFrontier.Topology.Sheaves.Cohomology.StrictlyPerfectRestriction.IteratedRestriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space with all universes equal and U an open subset; `restrictModules X U` restricts 𝒪_X-modules to the open subspace X|_U.

- `overFunctorIsoRestrictModules`: restriction to the slice sheaf of rings over U followed by the equivalence `sheafOfModulesEquivRestrict` is `restrictModules X U` (the identity isomorphism).
- `restrictModules X U` is additive and a left adjoint (instances).
- `restrictModulesFiniteFreeIso`: the restriction of 𝒪_X^{⊕n} is 𝒪_{X|_U}^{⊕n}.
- `isDirectSummandOfFiniteFree_restrictModules` and `isStrictlyPerfect_restrictComplex`: restriction preserves direct summands of finite free modules and strictly perfect complexes.

For an open V of X|_U, `dblIncl` is the inclusion of the twice restricted space into X, and `dblIncl_mem`, `mem_of_mem_image` and `mem_of_mem_image'` locate points of the image of V in X.

The module docstring announces an equivalence between modules on (X|_U)|_V and on X restricted to the image of V; the file does not contain it.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/StrictlyPerfectRestriction/IteratedRestriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 29 declarations of the source file 10 are kept. The 19 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
