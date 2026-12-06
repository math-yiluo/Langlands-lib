# The section algebra and its degree-zero structure map

Module `StacksFrontier.AlgebraicGeometry.RelativeProjFlat.GradedPieces`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of graded algebras A on a scheme S and an open `U ⊆ S`, `Stacks.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra.sectionRingAlgebra` equips the graded section ring with its `Γ(U, 𝒪_S)`-algebra structure by the structure map `strHom`. `toGradeZero_eq` identifies the corestriction of this map to degree zero with the composite of the structure map and the degree-zero projection. The equality is evaluated at each scalar, since the structure map already has degree-zero image. No affineness condition on U is assumed. The module docstring announces flatness results for the graded pieces and for degree-zero localizations of the section ring; none of them is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjFlat/GradedPieces.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 2 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Hom.id_appLE_hom`, `AlgebraicGeometry.flat_sections_of_isFlatOver_id`, `Stacks.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra.flat_away`, `Stacks.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra.flat_grading`, `Stacks.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra.gradingEquiv`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
