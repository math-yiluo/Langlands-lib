# The degree-one twist in relative very ampleness

Module `StacksFrontier.AlgebraicGeometry.RelativeVeryAmpleTwist.DegreeOne`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a graded sheaf algebra A on S satisfying the nested cocycle condition in degree n, `gluedChartIso` restricts the glued twist along the chart over an affine open U to the twisting sheaf 𝒪(n) of Proj Γ(U, A), and `chartTwistOneIsoPreimage` states the degree-one case on the inverse image of U. `isInvertibleModule_of_chartIso`: a module on the relative Proj whose chart restrictions are 𝒪(n) is invertible when every graded section ring over an affine open is generated in degree one over its degree-zero part.

For a quasi-coherent module E on S, `twistOne E` is the glued degree-one twist on `Proj_S(Sym E)`, whose degree-one cocycle condition holds unconditionally. `twistOneChartIso` identifies its chart restrictions with 𝒪(1), so `isInvertibleModule_twistOne` gives invertibility, Sym(E) being generated in degree one. `isDegreeOneTwist_twistOne` expresses the chart comparison on inverse images of affine opens of S.

The predicate `IsRelativelyVeryAmple f L` for an invertible L on X requires a quasi-coherent E, an immersion `i : X ⟶ Proj_S(Sym E)` over S and `L ≅ i^*(twistOne E)`; `isRelativelyVeryAmple_of_immersion` is its introduction rule. The bridge `isRelativelyVeryAmple_isDegreeOneTwist` uses `twistOne` as the witness for `Stacks.Tag01VMRelativeVeryAmple.IsRelativelyVeryAmple`. The result `isRelativelyAmple_of_isRelativelyVeryAmple` assumes quasi-compactness of f and the explicit `ProjOneBasisClause`, and applies the criterion for that predicate through the bridge.

The module docstring also announces a scoped invertibility instance for pullbacks and the transport of relative very ampleness along an isomorphism of the source; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01VM](https://stacks.math.columbia.edu/tag/01VM) | `IsRelativelyVeryAmple` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 4.4.2 | `IsRelativelyVeryAmple` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeVeryAmpleTwist/DegreeOne.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 11 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Tag01VMVeryAmple.isInvertibleModule_modulesPullback`, `Stacks.Tag01VMVeryAmple.isRelativelyVeryAmple_of_isIso`, `Stacks.Tag01VMVeryAmple.schemeProjectiveBundle_eq`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
