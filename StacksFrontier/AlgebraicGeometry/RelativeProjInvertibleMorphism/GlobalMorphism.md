# Gluing the morphism to relative Proj on the graded covering open

Module `StacksFrontier.AlgebraicGeometry.RelativeProjInvertibleMorphism.GlobalMorphism`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For graded power-map data P on `T → S` and relative Proj data for its graded algebra A, `datumIso` identifies the covering open of the induced datum over V with its image open in T, respecting inclusions. When V is affine, `chartOver` is the morphism from that image open to relative Proj obtained from the affine datum and the chart for `A(V)`. `homOfLE_chartOver` verifies compatibility for nested affine opens by transporting the compatibility of their induced data.

For affine V, `toBaseIso` identifies that same image open with the inverse image of V inside `U(P)`. `piece` expresses the chart morphism on this preimage. `homOfLE_piece` deduces compatibility for the locally directed affine preimage cover by comparing the inclusions into T. Thus `globalMorphism` glues the maps into `U(P) → Proj_S(A)`, and `ι_globalMorphism` computes its restriction to every piece. A separate overlap condition is not required beyond the nested-open compatibilities. The module docstring also announces the uniqueness of the glued morphism with this restriction property; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjInvertibleMorphism/GlobalMorphism.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 11 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.RelativeProjInvertibleMorphism.GradedPowerMap.eq_globalMorphism`, `Stacks.AlgebraicGeometry.RelativeProjInvertibleMorphism.GradedPowerMap.existsUnique_globalMorphism`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
