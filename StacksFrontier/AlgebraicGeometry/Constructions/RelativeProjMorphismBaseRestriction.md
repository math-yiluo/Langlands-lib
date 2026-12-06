# Compatibility of relative Proj morphisms on nested affine opens

Module `StacksFrontier.AlgebraicGeometry.Constructions.RelativeProjMorphismBaseRestriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `Z ⊆ V` be affine opens of S, let A be graded algebra data on S, and fix relative Proj data for A. Given `j : T′ → T`, take graded section data `ψ` for `A(V)` in the tensor powers of an invertible L on T, and `χ` for `A(Z)` in those of `j^*L` on T′. Assume in every natural degree that precomposing `χ` with restriction `A(V) → A(Z)` gives the pullback of the corresponding `ψ`-section.

`resLE_relativeChart` identifies the induced maps to relative Proj on the covering open of the precomposed `χ`-datum. One goes via the `χ`-open and the Z-chart, the other via j into the `ψ`-open and the V-chart. The proof combines functoriality in the graded ring, functoriality under module pullback, and the relative chart transition. The agreement is on the precomposed datum's open, not necessarily on all of the `χ`-open. The global uniqueness statement that the module docstring announces is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/RelativeProjMorphismBaseRestriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.RelativeProjFromSections.eq_of_homOfLE_eq`, `Stacks.AlgebraicGeometry.RelativeProjFromSections.subsingleton_homOfLE_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
