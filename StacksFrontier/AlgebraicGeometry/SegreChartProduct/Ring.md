# The two ring maps into a Segre chart

Module `StacksFrontier.AlgebraicGeometry.SegreChartProduct.Ring`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`chartMapLeft` and `chartMapRight` are the homogeneous localization maps into the Segre chart at xᵢyⱼ. On the left the substitution sends a variable xₖ to xₖyⱼ, so the denominator xᵢ goes to xᵢyⱼ. The right map uses the mirror substitution yₗ ↦ xᵢyₗ. Each is `HomogeneousLocalization.Away.map` of the substitution followed by `awayCongr`, the ring isomorphism between the degree-zero localizations away from two equal elements (here the image of the denominator and `genSub R X Y (i, j)`); `chartMapLeft_mk` and `chartMapRight_mk` compute them on fractions.

After the Segre chart is dehomogenized by setting xᵢ and yⱼ to one, each such map is the corresponding affine chart dehomogenization followed by inclusion into its own block of variables. This is proved at the level of polynomials (`segreDehom_substLeft`, `segreDehom_substRight`) and then carried through homogeneous fractions (`fromAwayS_chartMapLeft`, `fromAwayS_chartMapRight`). Under the tensor-product description of the Segre chart, the two maps are therefore the canonical inclusions a ↦ a ⊗ 1 and b ↦ 1 ⊗ b, after identifying the factor charts with their polynomial rings (`segreChartTensorIso_chartMapLeft`, `segreChartTensorIso_chartMapRight`). The module docstring also announces the formula for the inverse isomorphism on pure tensors; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SegreChartProduct/Ring.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 16 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.SegreChartProduct.segreChartTensorIso_symm_tmul`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
