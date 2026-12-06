# Comparison of ringed sites for an open subscheme

Module `StacksFrontier.AlgebraicGeometry.Duality.OpenImmersion.SheafHomSchemeOpenModel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an open U in a scheme S, the equivalence `U.overEquivalence.symm` identifies opens of U with objects of the slice site of opens of S over U. The instances `Stacks.SheafOfModules.overEquivalenceSymmFunctorIsDenseSubsite` and `Stacks.SheafOfModules.overEquivalenceSymmInverseIsDenseSubsite` give dense subsites in both directions. The instance `Stacks.SheafOfModules.overEquivalenceSymmFunctorIsContinuous` gives continuity in the direction from opens of U to the slice. These are the Mathlib topology instances rewritten in the ringed-site notation.

`Stacks.SheafOfModules.schemeOpenPhi` maps the structure sheaf of U, as a sheaf of rings, to the direct image of the slice-site structure sheaf along that continuous functor. It is the inverse of the component at the structure sheaf of the comparison of the two restrictions, hence is invertible by `Stacks.SheafOfModules.isIso_schemeOpenPhi`. The module docstring also lists the transport of the internal Hom sheaf between the two models, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/OpenImmersion/SheafHomSchemeOpenModel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 5 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.internalHomSchemeOpenIso`, `Stacks.SheafOfModules.internalHomSchemeOpenIso_hom_app`, `Stacks.SheafOfModules.overEquivalenceSymmInverseIsContinuous`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
