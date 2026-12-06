# Naturality and scalars in the affine cohomology comparison

Module `StacksFrontier.AlgebraicGeometry.AffineCohomologyComparison.Natural`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Fix an affine morphism `f : X ⟶ S`. For a morphism φ between quasi-coherent modules on `X`, `cohomologyIsoPushforward_naturality` shows that the map on `H^n(X, -)`, with scalars restricted along `f.appTop`, corresponds under `cohomologyIsoPushforward` to the map induced by pushforward on `H^n(S, f_* (-))`. This is naturality in the module of the comparison of [Stacks Project, Tag 089W](https://stacks.math.columbia.edu/tag/089W).

The key step is `singleRightDerivedUnit`, the natural unit `F(-)[0] ⟶ RF((-)[0])`, whose component at an `F`-acyclic object is the inverse of `rightDerivedFunctorPlusObjSingleIso` (`singleRightDerivedUnit_app`). Its naturality gives `rightDerivedFunctorPlusObjSingleIso_naturality` between acyclic objects, and from it the naturality of the collapse of the right derived functor of a composite, `rightDerivedPlusCollapseIso_naturality` in integer degrees and `rightDerivedCollapseIso_naturality` in natural degrees. The restriction-of-scalars factor is natural by `restrictScalarsRightDerivedIso_naturality`.

For a scheme `Y` over `Spec R`, `rightDerived_map_baseSmul_hom` shows that multiplication by `r : R` on `H^n(Y, F)`, through the structure morphism on global sections, is the cohomology map of `r • 𝟙 F`. Hence, for an affine `f : Y.left ⟶ S`, `cohomologyIsoPushforward_baseSmul` carries it to the map on `H^n(S, -)` induced by the pushforward of `r • 𝟙 F`. No morphism from `S` to `Spec R` is required.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineCohomologyComparison/Natural.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
