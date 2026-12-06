# Checking an immersion into relative Proj on degree-one charts

Module `StacksFrontier.AlgebraicGeometry.QuasiProjectiveCompactification.GlobalImmersion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a graded power map `P` for `f : X ⟶ S`, and a degree-one section `g` over an affine open `V` of `S`, `chartOpen` is the nonvanishing open of the associated section on `f⁻¹(V)`. The map `chartIncl` embeds it openly in the domain `P.coveringOpen` of the morphism to relative Proj. By `chartIncl_globalMorphism` the restriction of the global morphism is the affine chart morphism followed by the Proj chart inclusion. The range identity `range_chartIncl` identifies this source open with the entire preimage of the image of the distinguished open `D₊(g)` in relative Proj.

`ChartsAreImmersions` requires every point of `X` to be on such a degree-one chart whose morphism to the spectrum of the degree-zero localization is an immersion. It implies `coveringOpen_eq_top_of_chartsAreImmersions` and `isImmersion_globalMorphism_of_chartsAreImmersions`. The latter uses locality on the target via `isImmersion_of_forall_exists_isOpenImmersion`, which permits the preimage of a target open to be presented by any open immersion onto that preimage. It is essential that each chosen open is an entire preimage, not merely a smaller neighbourhood of a source point.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QuasiProjectiveCompactification/GlobalImmersion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
