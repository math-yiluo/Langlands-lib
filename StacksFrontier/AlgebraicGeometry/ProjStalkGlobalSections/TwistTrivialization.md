# Multiplication by a degree-one element in localized twists

Module `StacksFrontier.AlgebraicGeometry.ProjStalkGlobalSections.TwistTrivialization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a graded ring and x in its Proj, the degree-zero submodule of a localized twist is described by the span of homogeneous fractions with the degree difference prescribed by the twist. If a degree-one f lies outside the homogeneous prime of x, `mulPowTwistEquiv` compares the submodules of twists d and d+k by multiplication by fᵏ, for d an integer and k natural. The inverse is multiplication by f⁻ᵏ; checking the degree of homogeneous fractions proves that both linear maps preserve the indicated submodules.

In degree zero, `toFiber` embeds the homogeneous prime localization into the full localized module. Its range is exactly the untwisted degree-zero submodule, giving `degreeZeroModuleAtZeroEquiv`. On the Proj of a standard polynomial ring, `exists_X_notMem_asHomogeneousIdeal` uses the variable chart cover to supply a degree-one element outside each point. These results concern the localized degree-zero submodules; the module docstring also announces the identification of the stalk of 𝒪(−1) with that of 𝒪, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjStalkGlobalSections/TwistTrivialization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 30 declarations of the source file 23 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjStalkGlobalSections.mulPowTwistEquiv_mk`, `Stacks.AlgebraicGeometry.ProjStalkGlobalSections.twistMinusOneEquiv`, `Stacks.AlgebraicGeometry.ProjStalkGlobalSections.twistMinusOneStalkLinearEquiv`, `Stacks.AlgebraicGeometry.ProjStalkGlobalSections.twistingSheafMinusOneStalkEquiv`, `Stacks.AlgebraicGeometry.ProjStalkGlobalSections.val_twistMinusOneEquiv`, `Stacks.AlgebraicGeometry.ProjStalkGlobalSections.val_twistMinusOneEquiv_mk`, `Stacks.AlgebraicGeometry.ProjStalkGlobalSections.val_twistingSheafMinusOneStalkEquiv_germ`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
