# Finite chains of closed-point blowups

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.QuadraticTransformations.PointBlowupChain`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`PointBlowupChain` is a proposition indexed by its composite morphism to a scheme X and a subset T of X. It starts with the identity of X. A step blows up the reduced ideal of a closed point of the current scheme whose image in X lies in T, and composes with the preceding morphism.

`isNoetherian_of_isProper_over_noetherian` shows that a scheme proper over a Noetherian scheme is Noetherian, using local finite type and quasi-compactness.

The module docstring also announces composition of chains, total colength, and the principalization and domination statements; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/QuadraticTransformations/PointBlowupChain.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 6 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.ResolutionOfSurfaces.PointBlowupChain.comp`, `Stacks.ResolutionOfSurfaces.PointBlowupChain.isEffectiveCartierDivisor_comap`, `Stacks.ResolutionOfSurfaces.exists_pointBlowupChain_factorization`, `Stacks.ResolutionOfSurfaces.exists_pointBlowupChain_isEffectiveCartierDivisor`, `Stacks.ResolutionOfSurfaces.isNoetherian_blowUp`, `Stacks.ResolutionOfSurfaces.isNoetherian_of_pointBlowupChain`, `Stacks.ResolutionOfSurfaces.length_quotient_stalk_eq_zero_of_notMem_support`, `Stacks.ResolutionOfSurfaces.totalColength`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
