# Standard affine covering of polynomial Proj

Module `StacksFrontier.AlgebraicGeometry.ProjPolyChart.Cover`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In the polynomial ring on n+1 variables over a commutative ring, every monomial of positive total degree is divisible by a variable. Thus the irrelevant ideal lies in the ideal spanned by the variables. `iSup_basicOpen_X_eq_top` concludes that their standard opens cover Proj.

`affineChartCover` packages this finite cover, with the chart at each variable being the spectrum of the corresponding degree-zero homogeneous localization. Quasi-compactness follows from the finite affine cover in `compactSpace_proj`. The module docstring also announces that Proj is integral when R is a domain; that result is not in the file.

Stacks Project, Tag 01OM and Tag 01MY.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjPolyChart/Cover.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 6 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjPolyChart.eq_zero_of_mem_bot`, `Stacks.AlgebraicGeometry.ProjPolyChart.finite_affineChartCover_I₀`, `Stacks.AlgebraicGeometry.ProjPolyChart.genericPoint`, `Stacks.AlgebraicGeometry.ProjPolyChart.genericPoint_mem_basicOpen_X`, `Stacks.AlgebraicGeometry.ProjPolyChart.irreducibleSpace_proj`, `Stacks.AlgebraicGeometry.ProjPolyChart.isDomain_away`, `Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj`, `Stacks.AlgebraicGeometry.ProjPolyChart.isReduced_proj`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
