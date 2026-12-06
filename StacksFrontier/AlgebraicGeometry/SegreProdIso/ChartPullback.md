# Segre affine charts as pullbacks

Module `StacksFrontier.AlgebraicGeometry.SegreProdIso.ChartPullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over the coefficient ring `ULift ℤ`, with variables indexed by `Fin (n + 1)` and `Fin (m + 1)` and `p = (i, j)`, `chartProjLeft` and `chartProjRight` map the Segre chart `D₊(x_i y_j)` to `D₊(x_i)` and `D₊(y_j)`, respectively. Each is `Spec.map` of the degree-zero localization map `chartMapLeft` or `chartMapRight`, read through the isomorphisms `Proj.basicOpenIsoSpec` of the standard opens with the spectra of their degree-zero localizations. `chartProjLeft_ι` and `chartProjRight_ι` identify their composites with the target inclusions with the restrictions of the glued Segre projections, transporting the localization maps along the generator equalities.

`isPullback_SpecMap_includeRingHom` states that the spectrum of the tensor product of the two chart polynomial rings (in the variables other than `i`, resp. `j`) is their fibre product over `Spec (ULift ℤ)`; it is `AlgebraicGeometry.pullbackSpecIso` read as a pullback square, commutativity holding because `Spec (ULift ℤ)` is terminal. `isPullback_chartProj` transports that square along `specIsoOfRingEquiv` of `chartIso` and of `segreChartTensorIso` and along `Proj.basicOpenIsoSpec`, using `segreChartTensorIso_chartMapLeft` and `segreChartTensorIso_chartMapRight`, so that `chartProjLeft` and `chartProjRight` exhibit `D₊(x_i y_j)` as the fibre product of `D₊(x_i)` and `D₊(y_j)` over the terminal scheme `⊤_ Scheme`. Its source is one Segre chart; the statement is not yet the global product isomorphism.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SegreProdIso/ChartPullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
