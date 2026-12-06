# Graded commutativity after sheafification

Module `StacksFrontier.AlgebraicGeometry.SheafSymmetricAlgebra.Transport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let a graded presheaf algebra be given over a presheaf of rings mapping locally bijectively to a sheaf of rings. When the site admits the stated weak sheafification of abelian presheaves and locally bijective maps characterize its sheafification equivalences, degreewise sheafification preserves commutativity of multiplication (`heq_sheafify_mul_comm`, a heterogeneous equality since the degrees `i + j` and `j + i` differ as terms). On a common covering sieve both factors lift to sections before sheafification, where the products in either order agree. Separatedness then gives equality in the sheaves, identifying the target degrees using commutativity of addition. The module docstring also announces the same statement for `Stacks.GradedAlgebra.ofComparison`, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SheafSymmetricAlgebra/Transport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.GradedAlgebra.heq_ofComparison_mul_comm`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
