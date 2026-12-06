# A morphism to projective space from sections of an invertible sheaf

Module `StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Given n + 1 global sections of an invertible module sheaf L on a scheme X whose nonvanishing opens cover X, this file constructs a morphism to projective space by gluing the maps given by section ratios on those opens, under the two carried hypotheses named below.

The definition `chartRatio` views sₖ/sᵢ as a global function on the open subscheme where sᵢ is nonvanishing. These functions span the unit ideal by `span_range_chartRatio`, since sᵢ/sᵢ = 1. The definition `chartTransUnit` gives sⱼ/sᵢ as a unit on the overlap, and `chartRatio_agree` shows that multiplying the j-th family by this unit gives the i-th family there.

The theorem `exists_hom_projectiveSpaceAtUniverse` assumes that the nonvanishing opens cover X and gives a morphism to projective n-space over ℤ with the prescribed chart restrictions. The variant `exists_hom_projectiveSpaceAtUniverse_of_generatesStalks` uses stalkwise generation to obtain that cover. Given X ⟶ S in the same universe, `exists_hom_projectiveSpaceOver_of_generatesStalks` gives a morphism to relative projective space over S, with the same chart formulas after projection to the absolute space.

Naturality of the identification of ambient sections with global sections on an open subscheme transports the ratio cocycle to the chart maps. The earlier gluing theorem then applies, and the relative version uses the fiber product with S over the terminal scheme.

All three existence theorems retain `hA : HasPullbackNaturality` and `hB : HasUnitInvariance`, the inputs asserting naturality under pullback and invariance under common unit scaling of the section family. The conclusions address existence with the prescribed charts, one part of representability. The identification of L and its sections with the pullback of 𝒪(1) and its coordinate sections is a separate assertion. The hypothesis `hs : GeneratesStalks s` of the two generation variants is the library's own predicate that the germs of the sections generate every stalk of L; the file does not compare it with Mathlib's `SheafOfModules.GeneratingSections`.

References are Stacks Project Tag 01NE, Tag 01NA, Tag 01N9, Tag 01CY, and Tag 01VS.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveFromSections/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
