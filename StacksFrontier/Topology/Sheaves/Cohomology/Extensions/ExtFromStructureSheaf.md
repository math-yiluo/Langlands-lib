# Extensions of the structure sheaf and the cohomology of a ringed space

Module `StacksFrontier.Topology.Sheaves.Cohomology.Extensions.ExtFromStructureSheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X : Type u` be a topological space, `R` a `RingCat.{u}`-valued sheaf on its opens, so that (X, 𝒪_X) is a ringed space, and F a sheaf of 𝒪_X-modules. Ext and the derived category are the standard models. For every n : ℕ the file gives additive equivalences:

- `extEquivCohomology`: Extⁿ(𝒪_X, F) ≃+ Hⁿ(X, F), where Hⁿ(X, F) is `Hgroup R ⊤ n F`, the right derived functor of sections over X after forgetting the module structure (Tag 01E3);
- `extEquivModuleCohomology`: Extⁿ(𝒪_X, F) ≃+ the underlying group of the Γ(X, 𝒪_X)-module `((SheafOfModules.evaluation R (op ⊤)).rightDerived n).obj F`;
- `derivedHomEquivModuleCohomology`: the same with Extⁿ replaced by Hom_{D(𝒪_X)}(𝒪_X[0], F[0][n]), the group `Abelian.zExt`.

Each is a composite of existing comparisons: `SiteModules.extEquivCohomology` on the site of opens, `cohomologyIsoSiteCohomology`, and `ModuleComparison.rightDerivedEvaluationForgetIso` (Tag 01F1).

The equivalences are not shown to be natural in F or Γ(X, 𝒪_X)-linear, and in degree one they are not compared with the class of an extension (Tag 0B3A). The module docstring names results that the file does not contain.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/Extensions/ExtFromStructureSheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.SpaceModules.derivedHomEquivCohomology`, `Stacks.Cohomology.SpaceModules.extEquivCohomology_one`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
