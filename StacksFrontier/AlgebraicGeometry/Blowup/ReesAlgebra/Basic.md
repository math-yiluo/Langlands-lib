# The Rees algebra of an ideal sheaf, as a chosen datum

Module `StacksFrontier.AlgebraicGeometry.Blowup.ReesAlgebra.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For ideal sheaf data `I` on a scheme `X`, the Rees algebra `⊕ₙ Iⁿ` is constructed in another file of the library; this file exposes it as a datum chosen from an existence statement.

- `ReesAlgebraData I` is an abbreviation of `Stacks.Blowup.ReesAlgebraData I`, a graded algebra over the structure sheaf whose degree-`n` piece is affine-locally `Iⁿ`.
- `reesAlgebraData I` is a datum of that type, chosen by `Classical.choice` from `Stacks.Blowup.exists_reesAlgebraData I`.

`reesAlgebraData I` is not definitionally the library's other term `Stacks.Blowup.reesAlgebraData I` of the same type, so results about one do not pass to the other by unfolding; the module docstring records that identifying them makes later files time out. The file contains no theorems.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/ReesAlgebra/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
