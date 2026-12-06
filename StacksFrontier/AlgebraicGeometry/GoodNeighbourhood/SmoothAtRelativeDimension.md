# Relative dimension of a smooth neighbourhood from generic points

Module `StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.SmoothAtRelativeDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `p : X ⟶ Spec k` be locally of finite type over a field, T a closed subscheme of X (ideal sheaf data) and `s ∈ T` a point at which T is smooth over k. In `AlgebraicGeometry.GoodNeighbourhood.subschemeSmoothAt_of_smoothAt`, suppose that each generic point of an irreducible component of T specializing to s has relative dimension e in the field Chow dimension function (evaluated in X). Then s has an open neighbourhood in T smooth over k of relative dimension e (`SubschemeSmoothAt p T e`, at the image of s in X).

Inside the smooth locus one takes an integral open around s, using normality and local Noetherianity. Its generic point is a component generic point of T and has the prescribed dimension; on this integral open the topological local dimensions are all e. The dimension used at nonclosed points is the topological local dimension, not the dimension of their local rings. The generic-point dimension calculation uses [Stacks Project, Tag 02QO](https://stacks.math.columbia.edu/tag/02QO).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GoodNeighbourhood/SmoothAtRelativeDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
