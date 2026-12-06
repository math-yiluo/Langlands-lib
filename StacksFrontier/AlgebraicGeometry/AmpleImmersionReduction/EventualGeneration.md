# Pullback of the twisting sheaf for a chart-specified morphism

Module `StacksFrontier.AlgebraicGeometry.AmpleImmersionReduction.EventualGeneration`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Stacks.AmpleImmersionReduction.twistPullback` proves `TwistPullback f` for any morphism of schemes `f : X ⟶ S`. For an invertible module `M` and a finite family of global sections generating every stalk, suppose a morphism `p : X ⟶ ℙⁿ_S` lies over `f` and on each nonvanishing open its projection to integral projective space is the specified ratio morphism. Then `M` is isomorphic to the pullback of `𝒪(1)` along `p`.

The proof is one line: `Stacks.TwistPullbackChart.twistPullback_of_atUniverse` reduces `TwistPullback f` to its base-free form over the integral model, which `Stacks.TwistPullbackPinned.twistPullbackAtUniverse` proves unconditionally (both from other files). It does not require ampleness, does not construct `p`, and does not assert that `p` is an immersion. This supplies the twisting-sheaf input for Tag 01VS.

The module docstring announces Tag 01VS and part of Tag 01VT from two remaining named inputs; those results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AmpleImmersionReduction/EventualGeneration.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 1 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.AmpleImmersionReduction.TwistPassageUniform`, `Stacks.AmpleImmersionReduction.exists_immersion_projectiveSpaceOver_of_isAmple_of_two`, `Stacks.AmpleImmersionReduction.hasImmersionTwistOver_of_isAmple_of_chartImmersion`, `Stacks.AmpleImmersionReduction.immersionTwistGapUniform_of_uniformInputs`, `Stacks.AmpleImmersionReduction.immersionTwistGap_of_chartImmersion_twistPassage`, `Stacks.AmpleImmersionReduction.tfae_of_uniformInputs`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
