# Left differential graded modules and graded opposition

Module `StacksFrontier.Algebra.DifferentialGraded.LeftModule`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a differential graded algebra over a commutative ring `R`. The structure `DifferentialGraded.LeftModule` consists of a graded left `A`-module, with carrier in the universe of `R`, with an `R`-linear, square-zero differential of degree one satisfying `d(ax) = d(a)x + (−1)^|a| a d(x)` on homogeneous elements. The maps `LeftModule.Hom` preserve the action, grading and differential and form the morphisms of the category.

The constructions `leftToRightObject` and `rightToLeftObject` pass between left modules and right modules over the graded opposite of `A`. They preserve the underlying graded complex and insert the sign `(−1)^(|a||x|)` on the action of homogeneous elements, with the algebra carrier transported through the graded-opposite linear equivalence. The sign makes the opposite multiplication and right Leibniz rule compatible with the original action. The transported actions `leftToRightAction` and `rightToLeftAction` are obtained through the ring isomorphism `gradedOppositeModuleRingEquiv` and conjugation by the involutive degreewise linear twist `gradedSignTwistEquiv`, whose sign in degree `n` is `(−1)^(n(n+1)/2)` (`koszulQuadraticSign`).

The functors `leftToRightFunctor` and `rightToLeftFunctor` act by the same underlying linear maps on morphisms. The composites have the original actions by cancelling the transported signs, so `leftRightUnitIso` and `leftRightCounitIso` have identity underlying maps. The resulting `leftRightEquivalence` is packaged as an `OppositeEquivalence`, including a natural identification of the underlying graded complexes and the signed formula on actions.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0FQ0](https://stacks.math.columbia.edu/tag/0FQ0) | `leftRightEquivalence` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/LeftModule.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
