# Cohomology under scheme isomorphisms and charts of polynomial Proj

Module `StacksFrontier.AlgebraicGeometry.ProjectiveCohomology.ModelComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme isomorphism, `isZero_Hgroup_iff_pushforward_of_isIso` shows that vanishing of sheaf cohomology is unchanged under direct image. The proof reads the isomorphism `rightDerivedEvaluationTopPushforwardIso` of derived global sections through the comparison of module-valued and abelian-group-valued cohomology on both sides, restriction of scalars along `f.app ⊤` neither creating nor destroying vanishing. `pushforwardPullbackIso` identifies the pushforward of the pullback with the original sheaf, so `isZero_Hgroup_pullback_iff` gives the corresponding vanishing equivalence for pullback.

For Proj R[T₀,…,Tₙ], `polyGrading` names the standard polynomial grading, and `basicOpenXAtUniverse` gives the standard chart family with indices in the scheme universe. These charts cover and every nonempty finite indexed intersection is affine. `isQuasicoherent_twistingSheaf` derives quasi-coherence of each integer twist from its invertibility. The module docstring also announces the comparison of the two projective-space models over the integers, the correspondence of their twists, the Čech description of the cohomology of a twist, vanishing above degree n on the `Proj` model and a nonvanishing criterion for the top-degree object; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveCohomology/ModelComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 8 are kept. The 16 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
