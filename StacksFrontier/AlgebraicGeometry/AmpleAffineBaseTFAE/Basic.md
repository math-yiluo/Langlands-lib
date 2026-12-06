# From a projective-space immersion to relative ampleness

Module `StacksFrontier.AlgebraicGeometry.AmpleAffineBaseTFAE.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-compact morphism `f : X ⟶ S` with `S` affine and an invertible module `L` on `X`, suppose some positive tensor power of `L` is the pullback of the hyperplane sheaf along an immersion into projective space over `S`. Relative ampleness follows by the implication (5) ⇒ (2) of [Stacks Project, Tag 01VT](https://stacks.math.columbia.edu/tag/01VT), under two named hypotheses.

`TwistAmpleOverAffine` states that on `ℙⁿ_S`, for every `n` and every affine `S`, the hyperplane sheaf `𝒪(1)` is invertible and ample. From it, `isRelativelyAmple_projectiveSpaceTwistingSheaf` gives relative ampleness of `𝒪(1)` for the structure morphism `projectiveSpaceHom n S : ℙⁿ_S ⟶ S`, since over an affine base ampleness and relative ampleness agree, and `hasRelativeTwistImmersion_of_hasImmersionTwistOver` turns an immersion into `ℙⁿ_S` over `S` carrying `𝒪(1)` to `M` into an immersion witness with relatively ample twist. The main theorem `isRelativelyAmple_of_exists_hasImmersionTwistOver` then applies the relative ampleness criterion for such an immersion of a positive tensor power, which takes `AmplePullbackGap` as an input.

Both named hypotheses are arguments of the theorem. The immersion witness allows projective dimension zero. The implication (1) ⇒ (6) and the equivalence of conditions (1), (2), (5) and (6) announced in the module docstring are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AmpleAffineBaseTFAE/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 5 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Tag01VT.eventually_hasImmersionTwistOver_of_isAmple`, `Stacks.Tag01VT.tfae`, `Stacks.Tag01VT.tfae_tensorPowerModule`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
