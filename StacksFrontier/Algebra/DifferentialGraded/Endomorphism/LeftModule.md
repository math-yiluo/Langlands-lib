# The action of a left differential graded module on its cochain complex

Module `StacksFrontier.Algebra.DifferentialGraded.Endomorphism.LeftModule`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `L` be a left differential graded module over a differential graded algebra `A` over a commutative ring `R`. The map `DifferentialGraded.LeftModule.gradedDifferential` restricts the differential to each degree, and `toCochainComplex` forms the resulting cochain complex of `R`-modules, in the universe of `R`.

For homogeneous `a` of degree `n`, `actionLinear` gives left multiplication from degree `p` to degree `p+n`. The cochains `actionCochain` give the components of `leftAction` on a complex identified by a chosen isomorphism with the underlying complex of `L`. The formula `leftAction_apply` computes the action by conjugation through that isomorphism. The differential compatibility follows by transporting the module's signed Leibniz identity to homogeneous components. The maps `oppositeGradingEquiv` and `oppositeCochainIso` identify the homogeneous pieces and the cochain complex with those of the corresponding right module over the graded opposite.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Endomorphism/LeftModule.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
