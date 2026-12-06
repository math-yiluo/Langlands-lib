# The bimodule dual of a differential graded bimodule

Module `StacksFrontier.Algebra.DifferentialGraded.Module.InternalHomBimodule`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A, B be DG algebras over a commutative ring R, in the universe of R. Given a differential graded (A, B)-bimodule T, `DifferentialGraded.Bimodule.homDualModule` is the internal Hom of its right B-module into the regular right B-module. It has a right A-action by precomposition with the given left action on T. The file adds a left B-action: on homogeneous elements b and f it takes f to the map t ↦ b · f(t), a formula proved by `homDualBimodule_action_apply`.

The homogeneous left-multiplication maps `leftMulRegular` of the regular B-module (`regularBimodule`) are sent through the differential graded internal Hom functor (`homDualMap`). Compatibility with units, composition and the differential gives the differential graded left action `homDualLeftAction`, and right A-linearity of the resulting maps ensures compatibility with the existing right action. The definition `DifferentialGraded.Bimodule.homDualBimodule`, the (B, A)-bimodule structure on Hom^•_B(T, B), requires neither compactness nor a derived Hom hypothesis. It proves the bimodule-structure part of Tag 0BZ0, not its derived tensor–Hom comparison.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BZ0](https://stacks.math.columbia.edu/tag/0BZ0) | `homDualBimodule` | the (B, A)-bimodule structure on S = Hom(T, B) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/InternalHomBimodule.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 23 are kept. The 1 left out are not needed by the results for which the extract is made: `DifferentialGraded.Bimodule.homDualBimodule_leftAction`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
