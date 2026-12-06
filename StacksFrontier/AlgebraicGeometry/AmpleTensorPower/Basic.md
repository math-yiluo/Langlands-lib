# Nonvanishing opens under isomorphism and integer tensor powers

Module `StacksFrontier.AlgebraicGeometry.AmpleTensorPower.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a ringed space `X` whose stalk rings are local, let `e : L ≅ M` be an isomorphism of invertible module sheaves. `nonvanishingOpen_sectionsMap` states that the nonvanishing open of the image of a global section `s` of `L` under `e` is the nonvanishing open of `s`; it is the library's `Stacks.SheafOfModules.nonvanishingLocus_sectionsMap`, read as an equality of opens.

For a scheme `X` and an invertible `𝒪_X`-module `L`, `tensorPowerModules L n` is the integer tensor power `L^⊗n`, `n : ℤ`, of the ringed-space construction, declared as an object of `X.Modules`. The instance `algebraicGeometryIsInvertible_tensorPowerModules` makes it invertible for every `n`.

The module docstring also announces `(L^⊗n)^⊗k ≅ L^⊗(n k)` and the equality of the nonvanishing opens of `s` and `s^k`; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AmpleTensorPower/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 3 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.Invertible.algebraicGeometryIsInvertible_tensorPowerModule'`, `Stacks.SheafOfModules.Invertible.nonempty_tensorPowerModule'_pow_iso`, `Stacks.SheafOfModules.Invertible.nonvanishingOpen_sectionPow'`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
