# The inverse system of ideal-power quotients

Module `StacksFrontier.AlgebraicGeometry.FormalGeometry.Completion.AdicQuotientSystem`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The subsheaves IⁿF decrease with n (`idealPowerMultiple_antitone`), by the affine-local universal property and the analogous inequality for powers of ideals. For submodules N ≤ M of F, `submoduleInclusion` induces `quotientMapOfLE` from F/N to F/M, commuting with the quotient projections.

The definition `adicQuotientSystem` packages the quotients F/IⁿF as a functor from the opposite ordered category of natural numbers. Identities and composition follow by cancelling the epimorphic quotient projections. This constructs the tower, not its limit; the cone of quotient projections with vertex F, announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalGeometry/Completion/AdicQuotientSystem.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Algebraization.adicQuotientCone`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
