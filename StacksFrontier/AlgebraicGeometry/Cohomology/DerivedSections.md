# Sections on an open as a left exact functor

Module `StacksFrontier.AlgebraicGeometry.Cohomology.DerivedSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme `X` and an open `U`, `sectionsFunctor X U : X.Modules ⥤ ModuleCat Γ(X, U)` takes a sheaf of `𝒪_X`-modules to its module of sections over `U`, by Mathlib's `SheafOfModules.evaluation` at `U`. The instance `sectionsFunctor_additive` gives additivity, from `FlasqueAcyclic.evaluation_additive` applied as a term, and the instance `preservesFiniteLimits_sectionsFunctor` gives left exactness, from the corresponding evaluation functor.

The module docstring also announces the derived functor of sections on the bounded below derived category, its unit, the derived global sections and the proof that it is a right derived functor; none of them is in this file, which holds only the underived functor.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Cohomology/DerivedSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 3 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.derivedGlobalSections`, `Stacks.Cohomology.derivedSections`, `Stacks.Cohomology.derivedSectionsUnit`, `Stacks.Cohomology.isRightDerivedFunctor_derivedSections`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
