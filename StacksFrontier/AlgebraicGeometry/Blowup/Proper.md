# Separatedness and properness of blowup morphisms

Module `StacksFrontier.AlgebraicGeometry.Blowup.Proper`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finitely generated ideal `I` of a commutative ring `R`, the Rees algebra is of finite type over `R` and over its degree-zero part (`finiteType_reesAlgebra_of_fg`, `finiteType_reesGradingZero_of_fg`). Since `Proj` of a finite-type graded algebra is proper over the spectrum of its degree-zero part, `isProper_toSpec_of_fg` makes the affine blowup `toSpec I` proper. No Noetherian hypothesis is used.

For a scheme `S` and ideal sheaf data `ℐ`, `of_forall_toSpec` shows that a morphism property that is Zariski-local on the target holds for the blowup morphism `Stacks.Blowup.blowUpToBase ℐ` once it holds for `toSpec (ℐ.ideal U)` for every affine open `U`: over `U` the chart square and the restriction square are pullbacks of the same cospan, and `chartToOpen_eq` identifies the chart morphism with the affine model followed by `Spec Γ(S, U) ≅ U`. It yields the instance `instIsSeparatedBlowUpToBase`, with no hypothesis, and `isProper_blowUpToBase` when `ℐ(U)` is finitely generated for every affine open `U`. The module docstring also lists quasi-compactness of the affine blowup and a properness instance for a locally Noetherian base; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/Proper.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 7 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Blowup.compactSpace_of_fg`, `Stacks.Blowup.instIsProperBlowUpToBase`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
