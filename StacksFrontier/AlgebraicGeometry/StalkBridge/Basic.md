# From affine-local annihilation to annihilation at a generic stalk

Module `StacksFrontier.AlgebraicGeometry.StalkBridge.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a closed immersion i : W → X from an integral scheme and a generic point ξ of W, the stalk of W at ξ is a field (`isField_stalk_of_genericPoint`). The stalk map at ξ is surjective, so its kernel is the maximal ideal of the stalk of X at i(ξ) (`ker_stalkMap_eq_maximalIdeal`). By `exists_affineOpen_mem_ker_germ_eq`, each element of this maximal ideal is the germ of a section, over an affine open inside any given neighbourhood, killed by i.

`isMaximalIdealAnnihilated_of_app_killed`: if on every affine open the sections killed by i annihilate all sections of a module sheaf F on X, then `IsMaximalIdealAnnihilated F (i ξ)`: the maximal ideal annihilates the stalk of F at i(ξ). Represent a module germ on an open, shrink to an affine neighbourhood on which the scalar representative is killed, and use compatibility of germs with scalar multiplication (`germ_smul`). Neither coherence of F nor Noetherianness of X is required. `IsMaximalIdealAnnihilated` is the hypothesis of Tag 01YE; the module docstring also announces the conclusion of Tag 01YE as a predicate and its consequences for Tags 01YG and 01YH, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/StalkBridge/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 7 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.Tag01YEStalkBridge.HasGenericStalkIdealCoproductSub`, `Stacks.AlgebraicGeometry.Tag01YEStalkBridge.hasKilledIdealGenericIsoSubIn_of_hasGenericStalkIdealCoproductSub`, `Stacks.AlgebraicGeometry.Tag01YEStalkBridge.hasKilledIdealGenericIsoSub_of_hasGenericStalkIdealCoproductSub`, `Stacks.AlgebraicGeometry.Tag01YEStalkBridge.property_of_hasGenericStalkIdealCoproductSub`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
