# Chart morphisms from homogeneous ratios

Module `StacksFrontier.AlgebraicGeometry.Constructions.MorphismToProjFromSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a nonnegatively graded commutative ring, f homogeneous of positive degree, and U an open of a scheme X. A `HomogeneousRatios` family with values in `Γ(U, 𝒪_X)` yields a ring map `A_((f)) → Γ(U, 𝒪_X)`. `toSpecAway` composes the canonical map from U to the spectrum of its section ring with the spectrum map of this lift. The affine identification of `D₊(f)` with `Spec A_((f))` gives `chart`, and `chart_ι` identifies its composite with `chartToProj`. Every image point lies in `D₊(f)` by `chartToProj_base_mem`.

`toSpecAway_appTop` recovers the lift on global sections using the section-ring identifications. For `U′ ⊆ U`, `homOfLE_toSpecAway` shows the morphisms agree under restriction when their lifts do, by naturality of the canonical map to the spectrum of sections. Neither affineness of U nor an identification of U with a nonvanishing locus is assumed; A and X live in the same universe. The reading of the chart into the degree-`d` open and clause (a) of Tag 01N8, which the module docstring lists, are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/MorphismToProjFromSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 8 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.MorphismToProj.HomogeneousRatios.preimage_basicOpen_toDegreeOpen`, `Stacks.MorphismToProj.HomogeneousRatios.toDegreeOpen`, `Stacks.MorphismToProj.HomogeneousRatios.toProj_toDegreeOpen`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
