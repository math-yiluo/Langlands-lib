# Transport of the basis of nonvanishing opens

Module `StacksFrontier.AlgebraicGeometry.ChartBasis.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In `Stacks.Tag01VNChartBasis`, `isBasisNonvanishing_of_iso` transports clause (3) of Tag 01Q3, a basis of nonvanishing opens, from positive powers of an invertible module M to those of an isomorphic invertible module N. Each section is carried by the induced tensor-power isomorphism and its nonvanishing open is unchanged. `isBasisNonvanishing_pullback_iso` transports the same property along an isomorphism of schemes, using the underlying homeomorphism and the pullback formula for nonvanishing opens.

`ProjOneBasisClause` is the proposition that the positive powers of `𝒪(1)` furnish such a basis on the Proj of every nonnegatively graded ring generated over its degree-zero part by degree one. Invertibility of `𝒪(1)` is supplied by degree-one generation; the proposition is defined here rather than proved.

The module docstring also announces the chart passage from `Proj(A(V))` to `p⁻¹(V)`, a definition of relative very ampleness (Tag 01VM), and the content of Tag 01VN with `ProjOneBasisClause` as premise; those are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ChartBasis/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 3 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.Tag01VNChartBasis.HasRelativeVeryAmpleTwist`, `Stacks.Tag01VNChartBasis.chartTwistIso`, `Stacks.Tag01VNChartBasis.hasRelativeBasisImmersion_of_twistData`, `Stacks.Tag01VNChartBasis.isBasisNonvanishing_preimage_of_chart`, `Stacks.Tag01VNChartBasis.isRelativelyAmple_of_hasRelativeVeryAmpleTwist`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
