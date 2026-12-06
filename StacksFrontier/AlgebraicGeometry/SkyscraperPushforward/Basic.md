# Skyscraper pushforward and the stalk of a pullback

Module `StacksFrontier.AlgebraicGeometry.SkyscraperPushforward.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a continuous map f : X → Y and a point x, the direct image of a skyscraper sheaf at x identifies naturally with the skyscraper sheaf at f(x), for values in a category with a terminal object (`skyscraperSheafPushforwardIso`). Membership of x in the inverse image of an open is exactly membership of f(x) in that open, so the isomorphism is the identity. The file also packages the comparison of a presheaf's stalk with the stalk of its sheafification as a natural isomorphism (`stalkSheafifyNatIso`).

In the concrete categories with limits, colimits and the stated compatibility of the forgetful functor, taking mates under the stalk–skyscraper and inverse-image–direct-image adjunctions gives the natural identification of the stalk at x of a pullback sheaf with the original stalk at f(x) (`stalkSheafPullbackMateNatIso`). The module docstring also announces a second form of this identification, its naturality and further comparisons for schemes, which are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 21.9.1 | `skyscraperSheafPushforwardIso` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SkyscraperPushforward/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 3 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.SkyscraperPushforward.stalkInverseImageNatIso`, `Stacks.SkyscraperPushforward.stalkPresheafPullbackNatIso`, `Stacks.SkyscraperPushforward.stalkPullbackHom_homEquiv_symm`, `Stacks.SkyscraperPushforward.stalkPullbackHom_stalkMap`, `Stacks.SkyscraperPushforward.stalkSheafPullbackIso_naturality`, `Stacks.SkyscraperPushforward.stalkSheafPullbackNatIso`, `Stacks.SkyscraperPushforward.stalkSheafPullbackNatIso_hom_app`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
