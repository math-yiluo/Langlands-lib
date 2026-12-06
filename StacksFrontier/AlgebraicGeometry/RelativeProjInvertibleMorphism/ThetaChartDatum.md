# Factorization over affine charts of relative Proj

Module `StacksFrontier.AlgebraicGeometry.RelativeProjInvertibleMorphism.ThetaChartDatum`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let P be graded power-map data for `f : T → S` and a graded algebra sheaf A over S, and let r be its morphism from the covering open to the specified relative Proj of A. For affine `V ⊆ S`, `pieceIso` identifies the inverse image of V in the covering open with the covering open for the induced affine datum. `pieceIso_comp_ι` verifies that the identification respects the inclusions into T, using the inclusion identities for its two constituent isomorphisms.

`pieceLeg` follows that isomorphism by the morphism of the affine datum to `Proj A(V)`. `pieceLeg_comp_chart` identifies this composite followed by the relative Proj chart with r restricted to the piece, by the local characterization of r. The module docstring also announces the second leg into `f⁻¹(V)`, the identifications of the source and target of θ over a piece, the chart datum of θ, its nested compatibility condition, and the existence and uniqueness of the degreewise relative θ; none of these is in the file, which holds only the factorization of the scheme morphism.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjInvertibleMorphism/ThetaChartDatum.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 4 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 4 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
