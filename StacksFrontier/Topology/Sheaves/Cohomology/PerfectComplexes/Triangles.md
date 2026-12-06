# Derived functors of exact functors, and perfectness up to isomorphism

Module `StacksFrontier.Topology.Sheaves.Cohomology.PerfectComplexes.Triangles`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For abelian categories C, D, E with derived categories and additive functors preserving finite limits and finite colimits, `mapDerivedCategoryIsoOfNatIso` turns an isomorphism F ≅ G of functors C ⥤ D into an isomorphism of the induced functors on derived categories, and `mapDerivedCategoryCompIso` identifies the functor induced by F ⋙ G with the composite of the induced functors. Both are obtained by lifting an isomorphism of functors out of the cochain complexes through the localization at the quasi-isomorphisms.

For a ringed space X whose space, rings and modules share one universe u, the instances `instPreservesFiniteLimitsRestrictModules` and `instPreservesFiniteColimitsRestrictModules` record that restriction of 𝒪_X-modules to an open subspace is exact, and `isPerfect_of_iso` that an object of D(𝒪_X) isomorphic to a perfect object is perfect.

The module docstring announces that perfectness is two-out-of-three in distinguished triangles (Tag 08CR), together with auxiliary results; none of them is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/Triangles.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 5 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
