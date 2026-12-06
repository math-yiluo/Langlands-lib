# The Rees algebra as a sheaf of commutative algebras

Module `StacksFrontier.AlgebraicGeometry.Blowup.ReesAlgebraTotalModule`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an ideal sheaf I on a scheme X, `isCommutative_reesGradedAlgebra` records that multiplication in the graded Rees algebra commutes, by the sectionwise multiplication identity. `reesAlgebraSheaf` applies the graded-algebra-to-algebra-sheaf construction to obtain a sheaf of commutative 𝒪ₓ-algebras. The commutativity here is ordinary commutativity, with products landing in the sum of the two degrees.

The module docstring also announces the ungraded sheaf of rings ⨁ₙ Iⁿ, the total module of the graded module ⨁ₙ IⁿF with the inclusion of its homogeneous sections, and the identification of the sheaf of rings of `reesAlgebraSheaf`; none of these is in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 2 XII 4.2 | `reesAlgebraSheaf` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/ReesAlgebraTotalModule.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 2 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.Blowup.reesTotalIncl`, `Stacks.Blowup.reesTotalModule`, `Stacks.Blowup.reesUngradedSheaf`, `Stacks.Blowup.ringSheaf_reesAlgebraSheaf`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
