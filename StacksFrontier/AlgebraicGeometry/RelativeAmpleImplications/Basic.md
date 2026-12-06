# Relative ampleness from a twist immersion over an affine base

Module `StacksFrontier.AlgebraicGeometry.RelativeAmpleImplications.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → S be quasi-compact with S affine and L invertible. `isRelativelyAmple_of_exists_hasImmersionTwistOver` proves relative ampleness of L when some positive tensor power is the pullback of the hyperplane sheaf by an immersion into projective space over S. It takes `TwistAmpleOverAffine` as an explicit input, giving ampleness and invertibility of the hyperplane sheaf there. The proof applies `Stacks.Tag01VT.isRelativelyAmple_of_exists_hasImmersionTwistOver`, supplying its Tag 0B3E premise `AmplePullbackGap` by the theorem `Stacks.SectionExtension.amplePullbackGap`, so only Tag 02NN remains a hypothesis. This is the sufficient implication (5) ⟹ (2) in Tag 01VT, not the full equivalence. The module docstring also announces implications of Tag 01VU, an isomorphism-invariance lemma and Tag 01VT as an equivalence; these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeAmpleImplications/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.RelativeAmpleImplications.hasRelativeTwistImmersion_congr`, `Stacks.RelativeAmpleImplications.isRelativelyAmple_of_eventually_hasRelativeTwistImmersion`, `Stacks.RelativeAmpleImplications.isRelativelyAmple_of_exists_hasRelativeTwistImmersion`, `Stacks.RelativeAmpleImplications.tfae`, `Stacks.RelativeAmpleImplications.tfae_tensorPowerModule`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
