# The morphism of graded sections over an affine base chart

Module `StacksFrontier.AlgebraicGeometry.Constructions.RelativeProjMorphismFromSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `V ⊆ S` be affine and take relative Proj data for a graded algebra sheaf A, together with graded section data `ψ` for `A(V)` and an invertible module on a scheme T. `relativeChart` composes the glued map on `U(ψ)` to `Proj A(V)` with the relative chart, an open immersion by the base-change square (`chartIsOpenImmersion`).

For a homogeneous g of positive degree, `homOfLE_relativeChart_of_pos` computes the restriction on the nonvanishing open of `ψ(g)` as the dehomogenization chart followed by the relative chart. `preimage_image_basicOpen_relativeChart` identifies this open, read inside `U(ψ)`, with the inverse image of the image of `D₊(g)`. The absolute chart formula applies because an open immersion recovers an open by taking the inverse image of its image. `relativeChart_comp_toBase` computes the composite with the structure morphism to S as the glued map followed by `Proj A(V) → V` and the inclusion `V ⊆ S`, by the affine chart's cartesian square; there is no structural map `T → S` in these data.

The uniqueness of the local morphism and the glueing of local morphisms over a cover of the base, which the module docstring announces, are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/RelativeProjMorphismFromSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 5 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
