# Homomorphisms of sheaf graded algebras

Module `StacksFrontier.AlgebraicGeometry.RelativeProjMapDomain.Hom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For two sheaf graded algebras `A` and `B` over the same scheme `S`, `SheafGradedAlgebraHom A B` consists of a module morphism `app n : Aₙ ⟶ Bₙ` in each integer degree, preserving products and the unit on every open. The law `app_mul` compares the image in degree `i+j` of a product with the product of the images in degrees `i` and `j`; `app_one` gives the equality on units in degree zero. The morphisms live on the same base, with no change of scalars. The module docstring also announces the induced homomorphism of graded rings of sections over an open and its compatibility with restriction; these are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 3.5.6 | `SheafGradedAlgebraHom` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjMapDomain/Hom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 6 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
