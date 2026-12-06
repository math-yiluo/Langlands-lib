# The comparison of module-valued and abelian cohomology over an open

Module `StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.CompatibilityWithRestriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space, R a sheaf of rings on X (in one universe u), U an open of X and n ∈ ℕ. `canonicalSectionsForgetIso R U n` is an isomorphism of functors from sheaves of R-modules to abelian groups between the n-th right derived functor of the R(U)-module-valued sections functor `SheafOfModules.evaluation R (op U)` followed by forgetting to abelian groups, and the forgetful functor `SheafOfModules.toSheaf R` followed by the n-th right derived functor of abelian sections over U. It is the composite of `rightDerivedEvaluationForgetIso` (deriving the module-valued sections and forgetting at the end is deriving the composite with the forgetful functor) and `ModuleSheafCohomology.sectionsComparisonIso` (Tag 03FD), both from imported files, so it is given by one formula in every degree, without a choice. The docstrings tie it to Tag 01F1, part (1). The docstring contrasts it with `rightDerivedSectionsForgetIso`, said to use a choice; that isomorphism is defined as `canonicalSectionsForgetIso`.

The module docstring also announces the naturality of the comparison under restriction to a smaller open, with the lemmas leading to it; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/ModuleComparison/CompatibilityWithRestriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 1 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
