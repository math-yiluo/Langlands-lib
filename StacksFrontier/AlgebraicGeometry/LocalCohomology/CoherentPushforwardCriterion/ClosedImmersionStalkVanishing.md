# Vanishing of direct-image stalks off a closed image

Module `StacksFrontier.AlgebraicGeometry.LocalCohomology.CoherentPushforwardCriterion.ClosedImmersionStalkVanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism i : Z → X whose underlying map is a closed embedding, an 𝒪_Z-module M and x outside the image, `AlgebraicGeometry.isZero_stalkFunctor_pushforward_of_notMemRange` proves (i_*M)_x = 0 as an 𝒪_{X,x}-module. It applies the corresponding vanishing on ringed spaces, `Stacks.ClosedImmersion.isZero_stalk_modulePushforward_of_notMemRange`, the two direct images agreeing by definition; the statement of that equality of functors, which the module docstring lists, is not in this file. `subsingleton_stalk_pushforward_of_notMemRange` expresses the same fact for the stalk of the underlying abelian sheaf; `subsingleton_stalk_pushforward_of_notMemRange'` supplies the closed embedding from the closed-immersion assumption.

Stacks Project, Tag 00AE.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LocalCohomology/CoherentPushforwardCriterion/ClosedImmersionStalkVanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Modules.pushforward_eq_modulePushforward`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
