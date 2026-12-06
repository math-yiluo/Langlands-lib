# Sections of a coproduct on a quasi-compact site object

Module `StacksFrontier.AlgebraicGeometry.Spaces.CoproductCartesian`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a family `G : ι → SheafOfModules R` on a site, a cofan `c` of the family and an object X, `Stacks.Sites.coproductSectionsMap` is the `R(X)`-linear map from the direct sum `⨁ i, (G i)(X)` of the sections to the sections `c.pt(X)`, sending the `i`-th summand through the `i`-th injection (`coproductSectionsMap_lof`). It is stated as a `LinearMap` because the index universe is free of the module universe.

`Stacks.Sites.bijective_coproductSectionsMap`: if `c` is a colimit cofan and W is a quasi-compact object of the site (`J.IsQuasiCompactObject W`), the comparison over W is bijective; no further hypothesis on the site is needed. This is the elementwise form of Stacks 0935, part (2). The proof uses that taking sections over W preserves coproducts, so the sections of `c` form a colimit cofan of abelian groups; projections out of that cofan give injectivity, and the quotient of the sections by the range vanishes by the coproduct universal property, giving surjectivity.

The module docstring also announces results on modules on algebraic spaces cartesian on affine charts and on quasi-coherence of their coproducts and colimits, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Spaces/CoproductCartesian.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 5 are kept. The 6 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Space.bijective_sectionsBaseChange_coproduct`, `AlgebraicGeometry.Space.isCartesianOnAffineCharts_coproduct`, `AlgebraicGeometry.Space.isClosedUnderColimitsOfShape_discrete_quasicoherent_of_h03DX`, `AlgebraicGeometry.Space.isQuasicoherentOnSite_coproduct_of_h03DX`, `AlgebraicGeometry.Space.isQuasicoherentOnSite_coproduct_of_isCartesian`, `AlgebraicGeometry.Space.isQuasicoherent_colimit_of_h03DX`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
