# Čech cohomology functors of a covering for presheaves of modules

Module `StacksFrontier.Topology.Sheaves.Cohomology.CechDerivedComparison.Interface`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let O be a sheaf of rings on a topological space X and 𝒰 a `CechOpenCover` of an open U of X, everything in one universe u. In `Stacks.Cohomology.CechComparison`, `Modules O` is the category of presheaves of O-modules and `SectionModules O 𝒰` the category of modules over O(U). `cechCohomologyFunctor O 𝒰 n` is Čech cohomology Ȟⁿ(𝒰, −) from presheaves of O-modules to O(U)-modules: the degree-n cohomology of the Čech complex functor `presheafCechComplexFunctor` (Tag 01EJ). `cechCohomologyZeroFunctor` is its degree-0 case.

The instance `cechComplexFunctor_additive` deduces additivity of the Čech complex functor from its exactness, and `cechCohomologyFunctor_additive` gives additivity of each Ȟⁿ(𝒰, −).

The module docstring describes the comparison of Tag 01EN between Čech cohomology and the right derived functors of Ȟ⁰(𝒰, −), with the δ-functors involved and the parts of it that are proved; the file holds none of this, only the functors above.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/CechDerivedComparison/Interface.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 40 declarations of the source file 6 are kept. The 34 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
