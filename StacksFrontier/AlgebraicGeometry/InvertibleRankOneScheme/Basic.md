# Coverwise and pointwise triviality of invertible modules

Module `StacksFrontier.AlgebraicGeometry.InvertibleRankOneScheme.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isFiniteLocallyFreeOfRank_iff` shows that `AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank M r` and `Stacks.SheafOfModules.Invertible.IsFiniteLocallyFreeOfRank M r` are equivalent, given weak sheafification and `WEqualsLocallyBijective` for abelian groups on the slice sites: both ask for local free data indexed by types equivalent to `Fin r`. On a ringed space all of whose stalks are local rings, `isInvertible_iff_isLocallyTrivial` shows, through the rank-one criterion of Tag 0B8M, that a sheaf of modules is invertible exactly when some covering trivializes it.

On a scheme, whose stalks are local rings, `isInvertibleModule_iff_isFiniteLocallyFreeOfRank_one` and `isInvertibleModule_iff_isLocallyTrivial` characterize `Stacks.Ample.IsInvertibleModule X L` as finite local freeness of rank one and as local triviality; `isFiniteLocallyFreeOfRank_one_of_isInvertibleModule` is the forward direction of the first. `isInvertibleModule_of_forall_exists_mem_isoUnit_over` shows that L is invertible when every point has an open neighbourhood U with L|_U ≅ 𝒪_U, since these opens cover X.

The pointwise converse of the last statement and the two equivalences for `Stacks.SheafOfModules.IsInvertible`, announced in the module docstring, are not in this file.

Stacks Project, Tag 0B8M, Tag 01CS and Tag 01C6.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/InvertibleRankOneScheme/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 6 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.InvertibleRankOneScheme.exists_mem_isoUnit_over`, `Stacks.InvertibleRankOneScheme.isInvertibleModule_of_isFiniteLocallyFreeOfRank_one`, `Stacks.InvertibleRankOneScheme.isLocallyTrivial_of_isInvertibleModule`, `Stacks.InvertibleRankOneScheme.stacksIsInvertible_iff_isFiniteLocallyFreeOfRank_one`, `Stacks.InvertibleRankOneScheme.stacksIsInvertible_iff_isLocallyTrivial`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
