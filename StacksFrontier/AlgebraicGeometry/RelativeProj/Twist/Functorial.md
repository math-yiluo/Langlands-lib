# Functoriality of the fiber and section maps on twists

Module `StacksFrontier.AlgebraicGeometry.RelativeProj.Twist.Functorial`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For composable graded maps φ : A → B and ψ : B → C with the irrelevant-ideal conditions for each map and their composite, `fibreMap_comp` identifies the map at a point of Proj C with the two comparison maps in succession, using the contracted prime in B. This is composition of the localization maps. `sectionsMap_comp` evaluates the same identity pointwise for a section of the n-th twist, and `sectionsMap_comp'` gives equality of the section functions. The second comparison is taken over the inverse image of the original open in Proj B. The module docstring also announces identities for points and preimages under a composite, inheritance of bijectivity and invertibility of the twist comparison for a composite, and versions for a homomorphism presented as a composite; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProj/Twist/Functorial.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 3 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.ProjTwistComparison.bijective_sectionsMap_comp`, `Stacks.ProjTwistComparison.comapFun_comp`, `Stacks.ProjTwistComparison.comapFun_eq_comp`, `Stacks.ProjTwistComparison.comp_preimage`, `Stacks.ProjTwistComparison.isIso_twistMap_comp`, `Stacks.ProjTwistComparison.mem_comap_comap_of_eq_comp`, `Stacks.ProjTwistComparison.sectionsMap_apply_eq_comp`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
