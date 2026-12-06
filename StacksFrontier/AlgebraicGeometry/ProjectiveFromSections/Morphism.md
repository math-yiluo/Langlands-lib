# The map to projective space from generating sections

Module `StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.Morphism`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let L be an invertible module on X, and let s₀, …, sₙ be global sections generating L on stalks. On the nonvanishing open of sᵢ, `chartHom` is the morphism to ℙⁿ_ℤ attached to the ratios sₖ/sᵢ, which span the unit ideal. The opens cover X. The proof of `chart_agree` takes the morphism given by `exists_hom_projectiveSpaceAtUniverse_of_generatesStalks`, whose two conditional inputs are supplied by `Stacks.ProjGlobalSectionsAppTop.hasPullbackNaturality` and `hasUnitInvariance`, so the construction is unconditional; both chart maps on an overlap factor through that morphism. Gluing gives `toProjectiveSpaceAtUniverse`, with its chart restrictions in `ι_toProjectiveSpaceAtUniverse`.

For `f : X ⟶ S`, `toProjectiveSpaceOver` pairs this integral-model morphism with f to give X ⟶ ℙⁿ_S over S. The projection equations are `toProjectiveSpaceOver_fst` and `toProjectiveSpaceOver_snd`. The chart equation `ι_toProjectiveSpaceOver` reads the restriction after projection to the integral model. Generation, not a very ampleness assumption, suffices for this construction; it does not assert that the resulting morphism is an immersion.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveFromSections/Morphism.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
