# Pullback preserves invertibility of module sheaves

Module `StacksFrontier.AlgebraicGeometry.InvertiblePullback.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism `f : X ⟶ Y` of ringed spaces (carriers and rings in one universe u) and an invertible module sheaf L on Y, `Stacks.InvertiblePullback.isInvertible_pullback` gives invertibility of `f^*L`, both in the sense of `Stacks.SheafOfModules.IsInvertible`. A tensor inverse N pulls back to a tensor inverse: `f^*L ⊗ f^*N ≅ f^*(L ⊗ N) ≅ f^*𝒪_Y ≅ 𝒪_X`, by `pullbackTensorIso` (Tag 01CD) and `modulePullbackObjUnitIso`. There is no flatness condition.

`stacksIsInvertible_iff_algebraicGeometryIsInvertible` identifies the two invertibility predicates by `Iff.rfl` on a site with weak sheafification and `WEqualsLocallyBijective` for abelian groups, although the module docstring calls the two classes distinct constants that are not definitionally equal; and `isInvertible_pullback'` reads the result in the second spelling. `isInvertibleModule_pullback` and `isInvertibleModule_schemeModulesPullback` supply the scheme instances, for `Stacks.Ample.IsInvertibleModule`, in the ringed-space and scheme spellings of pullback, and `isInvertibleModule_restrict` applies to the restriction to an open subscheme. The restatement in the spelling `X.presheaf`, `X.ringCatSheaf.2` of the structure sheaf, announced in the module docstring, is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0B8L](https://stacks.math.columbia.edu/tag/0B8L) | `isInvertible_pullback` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/InvertiblePullback/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.InvertiblePullback.isInvertible_pullback_ringCatSheaf`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
