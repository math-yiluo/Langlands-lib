# Quasi-coherence of an ideal-power multiple

Module `StacksFrontier.AlgebraicGeometry.FormalGeometry.Completion.Quasicoherent.HigherDirectImage`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For ideal sheaf data I on a scheme X, n ≥ 0 and a quasi-coherent 𝒪_X-module F, `Stacks.Algebraization.isQuasicoherent_idealPowerMultiple` registers that the subsheaf IⁿF is quasi-coherent. It applies `idealPowerMultiple_isQuasicoherent` to the corresponding sheaf submodule. The instance concerns the multiple itself; the quasi-coherence of the higher direct images of these multiples and of their graded sum, and the maps between those direct images induced by sections of a power of I, announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalGeometry/Completion/Quasicoherent/HigherDirectImage.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Algebraization.higherDirectImageReesMultipleSmul`, `Stacks.Algebraization.isQuasicoherent_higherDirectImage_idealPowerMultiple`, `Stacks.Algebraization.isQuasicoherent_sigma_higherDirectImage_idealPowerMultiple`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
