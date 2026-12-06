# Quasi-separatedness from relative ampleness

Module `StacksFrontier.AlgebraicGeometry.PullbackExtension.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `f : X → S` with a relatively ample invertible module L, `quasiSeparated_of_isRelativelyAmple` gives quasi-separatedness of f. The inverse image of any affine open of S has an ample invertible module by restriction of L, hence is a quasi-separated space. The property is affine-local on the target.

If S also has an ample invertible module, `quasiSeparatedSpace_of_isRelativelyAmple` makes X quasi-separated as a space. Ampleness gives quasi-separatedness of S, and this combines with quasi-separatedness of f. The base ampleness condition is used for the assertion about X, not for the assertion about the morphism.

The module docstring and its title announce the section-extension statement of Stacks 01PW for the twisting module `f^* M`; that statement is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PullbackExtension/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Tag087SPullbackExtension.exists_tensorPow_tensorSection_pullbackModule`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
