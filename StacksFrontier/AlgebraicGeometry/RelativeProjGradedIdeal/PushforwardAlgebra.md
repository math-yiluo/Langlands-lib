# Direct image of a graded algebra sheaf

Module `StacksFrontier.AlgebraicGeometry.RelativeProjGradedIdeal.PushforwardAlgebra`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `p : X → S` and a sheaf A of `ℤ`-graded `𝒪_X`-algebras, `Stacks.AlgebraicGeometry.PushforwardGradedAlgebra.pushforwardGradedAlgebra` has pieces `p_* A_n`. Over `U ⊆ S`, `pushforwardMul` and `pushforwardOne` use multiplication and the unit over `p⁻¹U`, with `𝒪_S(U)` acting through `p^#`.

The bilinearity, restriction compatibility, and algebra identities are those of A on the inverse-image opens. In the same way commutativity of A gives commutativity of the direct image (`isCommutative_pushforwardGradedAlgebra`). This construction does not require or assert quasi-coherence. The module docstring also announces the packaging of the direct image as sheaf-level graded algebra data, the inheritance of vanishing in negative degrees and lemmas computing its pieces, multiplication and unit; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjGradedIdeal/PushforwardAlgebra.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 4 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.PushforwardGradedAlgebra.pushforwardGradedAlgebra_mul_app`, `Stacks.AlgebraicGeometry.PushforwardGradedAlgebra.pushforwardGradedAlgebra_one_eval`, `Stacks.AlgebraicGeometry.PushforwardGradedAlgebra.pushforwardGradedAlgebra_piece`, `Stacks.AlgebraicGeometry.PushforwardGradedAlgebra.pushforwardSheafGradedAlgebra`, `Stacks.AlgebraicGeometry.PushforwardGradedAlgebra.pushforwardSheafGradedAlgebra_piece`, `Stacks.AlgebraicGeometry.PushforwardGradedAlgebra.vanishesInNegativeDegrees_pushforwardGradedAlgebra`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
