# Bimodule structures on a fixed right differential graded module

Module `StacksFrontier.Algebra.DifferentialGraded.Endomorphism.Bimodule`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A and B be differential graded algebras over a commutative ring R and M a fixed right differential graded B-module. `DifferentialGradedModule.IsRightLinearCochain` says that a degree-n endocochain of the underlying complex arises from a degree-n homogeneous map of right B-modules: its component from degree p to p+n agrees with that map on every homogeneous input.

`DifferentialGradedModule.BimoduleStructure A B M` consists of a left action of A on that underlying complex for which the action cochain of each homogeneous a is right B-linear in this sense. The right action is fixed. The module docstring also announces the correspondence of such structures with homomorphisms into the right B-linear endomorphisms of M; it is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Endomorphism/Bimodule.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.RightLinearEndomorphismHom`, `DifferentialGradedModule.bimoduleStructureEquivRightLinearEndomorphismHom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
