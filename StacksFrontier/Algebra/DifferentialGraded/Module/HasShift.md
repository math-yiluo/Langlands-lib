# Integer shifts of differential graded modules

Module `StacksFrontier.Algebra.DifferentialGraded.Module.HasShift`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For right DG modules over a DG algebra A over a commutative ring, the file makes the shift functors M ↦ M[k] a ℤ-shift on the category. The comparisons `DifferentialGradedModule.shiftZeroIso` and `shiftAddIso` identify the zero shift with the identity and the shift by a+b with shifting first by a and then by b. Their components are identity maps on underlying modules; the proofs match the degrees and the signs in the differentials. The coherence identities also reduce to identity maps on underlying elements. Thus `shiftMkCore` supplies the `HasShift` structure `instHasShift`, and `shiftFunctor_eq_shiftFunctor` identifies its functors with the given shift functors.

Shifting a homotopy by k multiplies its map by (−1)^k. The same sign occurs in the shifted differential, so the two signs cancel in the homotopy equation. The instance `homotopyRelCompatibleWithShift` is the compatibility needed to transport the shift through the homotopy quotient.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/HasShift.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 14 are kept. The 1 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.instShiftFunctorAdditive`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
