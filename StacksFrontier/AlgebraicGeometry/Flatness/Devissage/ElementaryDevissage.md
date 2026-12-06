# Elementary dévissage near a point of fibre support

Module `StacksFrontier.AlgebraicGeometry.Flatness.Devissage.ElementaryDevissage`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → S be locally of finite type and F a finite-type quasi-coherent module. At a point x in the support of the module on its fibre, `exists_elementaryDevissage` proves Tag 057S: the structure `ElementaryDevissage` is nonempty. Its data are elementary étale neighbourhoods U of x and V of f(x) with a map U → V over f, a finitely presented closed immersion i : Z → U, a finite map π : Z → Y to a scheme Y smooth of relative dimension n over V with i ≫ (U → V) = π ≫ h, and a finite-type quasi-coherent module G on Z with i_* G isomorphic to the pullback of F to U. All four schemes U, V, Z and Y are affine. The number n is the local dimension of the fibre support at x, and every fibre of h is geometrically integral. A point z of Z maps to the points of U and V; it is the only point of Z over π(z), and the residue field of Y at π(z) is purely transcendental over that of V at its point.

The proof restricts f to affine opens around x and f(x), which keeps the local dimension of the support, and composes the resulting neighbourhoods with the open immersions. In the affine case Tag 057Q gives a finitely presented closed subscheme carrying F whose fibre has the support as image, `topologicalKrullDimAt_fiber_eq_supp` identifies the two local dimensions, the finite-over-smooth description of Tag 057L is applied to that subscheme, its étale neighbourhood is lifted across the base-changed closed immersion, and the module is transported along the pullback squares.

The singleton-fibre lemmas that the module docstring lists among the main results are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [057S](https://stacks.math.columbia.edu/tag/057S) | `exists_elementaryDevissage` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Devissage/ElementaryDevissage.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 52 declarations of the source file 49 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.ElementaryDevissage.exists_of_supp_eq_univ`, `AlgebraicGeometry.ElementaryDevissage.preimage_i_singleton`, `AlgebraicGeometry.ElementaryDevissage.preimage_π_singleton`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
