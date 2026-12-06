# Inverse images of standard opens under the projective morphism of a section family

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpaceSections.Preimage`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let L be an invertible module on a scheme X and s₀, …, sₙ global sections of L. By `basicOpen_divBySection`, on the nonvanishing chart of sⱼ the basic open of the quotient sᵢ/sⱼ is the trace of the nonvanishing open of sᵢ. This follows by using sⱼ as a basis, so that the germ of the quotient is a unit exactly when sᵢ is nonvanishing. `ι_image_basicOpen_chartRatio` gives the formula for the image of that basic open under the inclusion of the chart.

If the nonvanishing charts of the family cover X, `morphismAtUniverse_preimage_basicOpen` proves that the inverse image of the standard open D₊(Tᵢ) (`standardOpen`) under the glued morphism to absolute projective space is exactly the nonvanishing open of sᵢ. Both opens agree after intersection with each chart, by the local inverse-image formula; the cover gives equality globally. The module docstring also announces the same statement for the lift of the morphism to relative projective space over a base; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpaceSections/Preimage.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.ProjectiveSpaceSections.morphismOver_preimage_basicOpen`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
