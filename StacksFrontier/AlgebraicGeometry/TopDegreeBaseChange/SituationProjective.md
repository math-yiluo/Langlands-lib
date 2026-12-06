# Top-degree base change for projective space over a ring

Module `StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.SituationProjective`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For projective n-space ℙⁿ_R over a ring, the standard affine chart cover, whose pairwise intersections are compact (`isCompact_chart_inf`), gives quasi-compactness and quasi-separatedness (the instances `compactSpace_projectiveSpaceOverRing` and `quasiSeparatedSpace_projectiveSpaceOverRing`). For any scheme X, a module ℱ and q ∈ ℕ, the ℤ-indexed right derived functor of module-valued global sections vanishes at ℱ in degree q if and only if `Hgroup` does (`isZero_rightDerivedPlus_moduleGlobalSections_iff_isZero_Hgroup`). With this, the vanishing of quasi-coherent cohomology of ℙⁿ_R above n (Tag 01YS) and the affine-base comparison (Tag 01XK) give vanishing of the higher direct images above n along ℙⁿ_R ⟶ Spec R (`isZero_rightDerivedPlus_pushforward_of_lt`).

`TopDegreeBaseChangeSituation.ofProjectiveSpace` packages the projection and any supplied cartesian base-change square as a top-degree base-change situation with d = n (Tag 0EX3); the `simp` lemmas `ofProjectiveSpace_d`, `ofProjectiveSpace_f` and `ofProjectiveSpace_f'` record its degree, morphism and base-changed morphism. Applying the general theorem gives, in `isZero_rightDerivedPlus_pushforward_baseChange_projectiveSpace`, vanishing of the higher direct images above n for quasi-coherent modules along the base-changed morphism. The new base can be an arbitrary scheme; no affineness hypothesis on it is needed for this application.

## Watch for

The module docstring also announces variants with a canonical or identity square and results on the degree-n object, through the Čech complex of the charts; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/SituationProjective.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 10 are kept. The 10 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.TopDegreeBaseChangeSituation.isZero_cohomology_baseChange_projectiveSpace`, `Stacks.AlgebraicGeometry.TopDegreeBaseChangeSituation.not_isZero_topDirectImage_of_not_isZero_Hgroup`, `Stacks.AlgebraicGeometry.TopDegreeBaseChangeSituation.not_isZero_topDirectImage_of_not_isZero_cechHomology`, `Stacks.AlgebraicGeometry.TopDegreeBaseChangeSituation.ofProjectiveSpaceBaseChange`, `Stacks.AlgebraicGeometry.TopDegreeBaseChangeSituation.ofProjectiveSpaceSelf`, `Stacks.AlgebraicGeometry.TopDegreeBaseChangeSituation.ofProjectiveSpaceSelf_d`, `Stacks.AlgebraicGeometry.TopDegreeBaseChangeSituation.ofProjectiveSpaceSelf_f'`, `Stacks.ProjectiveCohomology.isZero_Hgroup_iff_isZero_cechHomology_chart`, `Stacks.ProjectiveCohomology.isZero_Hgroup_of_isZero_rightDerivedPlus_pushforward`, `Stacks.ProjectiveCohomology.isZero_rightDerivedPlus_pushforward_of_isAffineHom_structure`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
