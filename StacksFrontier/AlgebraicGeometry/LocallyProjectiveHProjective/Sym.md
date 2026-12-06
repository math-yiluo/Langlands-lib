# Projectivity over affine opens and local H-projectivity

Module `StacksFrontier.AlgebraicGeometry.LocallyProjectiveHProjective.Sym`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For the symmetric algebra of a module, `exists_smul_oneG` writes every degree-zero element as a scalar multiple of the unit, and `exists_sum_smul_ιG` expresses degree-one elements in the images of a finite spanning family of the module. For a quasi-coherent module `E` on a scheme, with `IsQuasicoherentPieces E` for its graded symmetric algebra and an affine open `V`, `exists_smul_one_eq` and `exists_strHom_eq` identify degree zero of the sheaf symmetric algebra on `V` with the image of the base functions, in the sense that each degree-zero section is in that image. They use the sheafification comparison on affine opens. If `E` is of finite type, `exists_fin_span_piece_one` and `exists_fin_span_grading_one` give finite spanning families in degree one, using finite generation of sections of `E` over `V`.

For a projective morphism in the projective-bundle sense (`StacksIsProjective`), `isProjectiveMorphism_pullback_snd_of_isProjective` gives H-projectivity after base change along any affine open of the base: the degree-zero and degree-one facts above, with generation in degree one (`Stacks.SymGraded.isGeneratedInDegreeOneAt_schemeSheafGradedAlgebra`), are the hypotheses of `isProjectiveMorphism_pullback_snd_of_degreeOne`, applied to the symmetric algebra of the bundle's module. `isProjectiveMorphism_morphismRestrict_of_isProjective` restates the result for the restriction, by the isomorphism between the restriction and that base change.

`isLocallyProjectiveMorphism_of_isLocallyProjective` refines a projective cover by affine opens and applies the restriction result on the refinement. Together with the reverse implication `isLocallyProjective_of_isLocallyProjectiveMorphism`, proved elsewhere, this gives `isLocallyProjective_iff_isLocallyProjectiveMorphism` (Tag 01WB). The equivalence is local on the base; the argument does not identify the two global predicates over a general base.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01WB](https://stacks.math.columbia.edu/tag/01WB) | `isLocallyProjectiveMorphism_of_isLocallyProjective` | (1) ⟹ (2): locally projective implies locally H-projective |
| [01WB](https://stacks.math.columbia.edu/tag/01WB) | `isLocallyProjective_iff_isLocallyProjectiveMorphism` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LocallyProjectiveHProjective/Sym.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
