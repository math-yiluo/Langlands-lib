# Pushforward along a bundled closed quotient of ringed spaces

Module `StacksFrontier.AlgebraicGeometry.Bridge.SchemeBridge`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a closed quotient morphism `S : ClosedQuotientMorphismOfRingedSpaces` with underlying morphism `S.i`, the instances `Stacks.Tag08KS.ClosedQuotient.modulePushforward_full` and `modulePushforward_faithful` make pushforward of modules along `S.i` full and faithful. The theorem `modulePushforward_essImage_iff` (Tag 08KS) characterizes its essential image: a module is a pushforward exactly when, on every open U, each section of the kernel ideal `S.kernelIdeal U` kills every section of the module over U. The bundle supplies the closed embedding and the local surjectivity of the structure map that the general theorems of `StacksFrontier.AlgebraicGeometry.Bridge.Basic` and `Bridge.EssentialImage` require.

The module docstring also announces the same statements for a closed immersion of schemes, including the criterion for the unit of `i^* ⊣ i_*` to be an isomorphism; those results are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Bridge/SchemeBridge.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 3 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.Tag08KS.ClosedQuotient.kernelIdeal_eq`, `Stacks.Tag08KS.ClosedQuotient.modulePushforward_fullyFaithful`, `Stacks.Tag08KS.essImage_pushforward_iff_of_isClosedImmersion`, `Stacks.Tag08KS.faithful_pushforward_of_isClosedImmersion`, `Stacks.Tag08KS.faithful_schemeModulesPushforward_of_isClosedImmersion`, `Stacks.Tag08KS.full_pushforward_of_isClosedImmersion`, `Stacks.Tag08KS.full_schemeModulesPushforward_of_isClosedImmersion`, `Stacks.Tag08KS.isIso_unit_app_iff_of_isClosedImmersion`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
