# Gluing the two Segre projections

Module `StacksFrontier.AlgebraicGeometry.SegreGlue.Glue`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over a commutative ring R, with variable types X, Y in a common universe and the indicated graded algebra structures, `projLeftGlued` and `projRightGlued` map the Proj of the Segre ring to the Proj of each polynomial ring. The two `iSup_basicOpen_substLeftGraded_X_eq_top` and `iSup_basicOpen_substRightGraded_X_eq_top` identities express the coverage by charts D₊(xᵢyⱼ).

On the chart at `(i, j)`, written as the locus where the substitution `xₖ ↦ xₖyⱼ` is defined at `xᵢ`, the left projection is the local morphism `mapAwayHom` of that substitution. `mapAwayHom_substLeft_compat` shows that the local morphisms of the charts at `(i, j)` and `(i', k)` agree on their overlap: by the minor relation the overlap lies where both substitutions are defined at the degree-two element `xᵢxᵢ'`, `homOfLE_mapAwayHom` moves both local morphisms to that element, and `homOfLE_mapAwayHom_comm` with `crossComm_substLeftGraded` compares them there. `mapAwayHom_substRight_compat` is the mirror image, at `yⱼyₖ`. The morphisms are then glued with `Scheme.Cover.glueMorphisms` over the cover by the charts and transported to the whole Proj along `Scheme.topIso` and `Scheme.isoOfEq`. `ι_projLeftGlued` and `ι_projRightGlued` say that the restriction of each glued morphism to a chart is the corresponding `mapAwayHom`. Nothing here concerns the pair of projections or a product of projective spaces. The module docstring also announces that on each chart the glued morphisms agree with the partially defined Segre projections; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SegreGlue/Glue.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 10 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.SegreGlue.ι_projLeftGlued_eq_projLeft`, `Stacks.AlgebraicGeometry.SegreGlue.ι_projRightGlued_eq_projRight`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
