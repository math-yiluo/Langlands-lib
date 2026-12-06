# Upper truncation and total right derived functors

Module `StacksFrontier.AlgebraicGeometry.Duality.AffineVanishing.DerivedBounds`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a scheme, F : X.Modules ⥤ B an additive functor into an abelian category, and RF : D(X.Modules) ⥤ D(B) with a natural transformation α making RF a total right derived functor of F (`IsRightDerivedFunctor` for the quasi-isomorphisms). `isIso_app_isKInjective_of_isRightDerivedFunctor` shows that α is invertible at every K-injective complex. The proof uses the existence of K-injective replacements of complexes of 𝒪_X-modules.

`isIso_homologyFunctor_map_rightDerivedFunctor_truncLEι` (Tag 08D4 (1)) shows that for i ≤ a the map Hⁱ(RF(τ_{≤a}E)) → Hⁱ(RF(E)) is an isomorphism. RF is triangulated and carries the term τ_{≥a+1}E of the truncation triangle into degrees at least a + 1; vanishing of its cohomology in degrees i − 1 and i gives the assertion by the long exact sequence. The statement assumes that E has quasi-coherent cohomology sheaves, but the proof does not use this hypothesis.

The module docstring also announces the identification of RF at a K-injective complex with the termwise image and the preservation of lower bounds by RF; neither is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08D4](https://stacks.math.columbia.edu/tag/08D4) | `isIso_homologyFunctor_map_rightDerivedFunctor_truncLEι` | part (1) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/AffineVanishing/DerivedBounds.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isGE_rightDerivedFunctor_obj`, `Stacks.SmallDerivedCategory.rightDerivedKInjectiveIso`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
