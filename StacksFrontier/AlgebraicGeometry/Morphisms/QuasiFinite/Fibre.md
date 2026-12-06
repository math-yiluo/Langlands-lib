# Quasi-finiteness over a generic point

Module `StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.Fibre`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X ⟶ Y` be locally of finite type and η the generic point of an irreducible component of Y. In `AlgebraicGeometry.quasiFiniteAt_over_genericPoint_tfae`, the following are equivalent: every point over η is generic in an irreducible component of X; f is quasi-finite at every point over η; f is quasi-finite at each generic point of a component of X over η.

A fibre-component generic point is generic in X, since any generization maps to η and thus belongs to the fibre. Quasi-finiteness makes it closed there, so the component is a singleton. Conversely, if all points over η are generic in X, the fibre has no strict specializations, giving the closedness and generization criterion.

The module docstring also announces that a finite-type morphism is quasi-finite at only finitely many points of a fibre; that result is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BAH](https://stacks.math.columbia.edu/tag/0BAH) | `quasiFiniteAt_over_genericPoint_tfae` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/QuasiFinite/Fibre.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.finite_setOf_mapsTo_and_quasiFiniteAt`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
