# Comparing module and abelian sheaf cohomology over an open

Module `StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.SectionsOverAnOpen`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of rings R on a space X and an open U, the two comparisons in this file relate the cohomology of module-valued sections to the cohomology of the underlying abelian sheaf.

## Natural isomorphisms

In `Stacks.Cohomology.ModuleComparison`, `rightDerivedCompIso` applies to additive functors F, G and H between abelian categories, with injective resolutions in the source of F and H and G preserving homology. Given F ⋙ G ≅ H, it identifies RⁿF ⋙ G with RⁿH for every n ∈ ℕ. It is computed on the chosen injective resolutions, through `homologyMapFunctorIso` (G commutes with degree-n homology of ℕ-indexed cochain complexes) and its consequence `mapComplexHomologyIso`.

- `rightDerivedEvaluationForgetIso` identifies the derived R(U)-module-valued sections functor `SheafOfModules.evaluation R (op U)` followed by forgetting to abelian groups with the right derived functor of the composite `SheafOfModules.toSheaf R ⋙` (abelian sections over U). Underived, `evaluationCompForgetIso` identifies these two functors; it is the identity isomorphism, the functors being definitionally equal.
- `underlyingSectionsIso` identifies the latter derived functor with first forgetting to abelian sheaves and then taking the n-th right derived functor of sections over U. It is `ModuleSheafCohomology.sectionsComparisonIso` of an imported file (Tag 03FD) at the site of opens.

The instances `sheafSections_additive`, `sheafSections_preservesFiniteLimits` and `moduleEvaluation_additive` make the sections functors additive and abelian sections left exact.

The sheaf comparisons share one universe for the space, rings and modules. They are the two parts of the comparison of Tag 01F1, part (1); the module docstring places the composite in a module that is not part of this library; here it is `canonicalSectionsForgetIso`, in a file that imports this one. The docstring also announces the normalization of `underlyingSectionsIso` in degree 0, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/ModuleComparison/SectionsOverAnOpen.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 9 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.ModuleComparison.underlyingSectionsIso_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
