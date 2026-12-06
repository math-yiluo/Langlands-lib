# The subsheaf of ideal-power multiples and its quotient

Module `StacksFrontier.AlgebraicGeometry.FormalGeometry.IdealPowerQuotient`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme X, an ideal sheaf I given as `X.IdealSheafData`, n ∈ ℕ and a sheaf of modules M, `idealPowerMultiple` defines IⁿM as the infimum of all subsheaves containing the module of multiples I(U)ⁿΓ(M,U) on every affine open U. The lemma `idealPowerMultiple_le_iff` states this universal property as an equivalence of subsheaf containment and the corresponding affine tests. The abbreviation `idealPowerQuotient` is the cokernel of the inclusion IⁿM → M.

These constructions do not require M to be quasi-coherent. The adic inverse systems and their inverse limits, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalGeometry/IdealPowerQuotient.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 3 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
