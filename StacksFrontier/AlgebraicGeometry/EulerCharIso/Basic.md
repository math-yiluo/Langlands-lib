# Cohomology, Euler characteristic and line-bundle degree are isomorphism invariants

Module `StacksFrontier.AlgebraicGeometry.EulerCharIso.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let k be a field and f : X ⟶ Spec k, with X and k in one universe. `cohomologyOverFieldFunctor k f n` is degree-n cohomology over k as a functor from modules on X to k-vector spaces: the n-th right derived functor of evaluation on the whole space, followed by restriction of scalars along f. An isomorphism e : ℱ ≅ 𝒢 gives Hⁿ(X, ℱ) ≅ Hⁿ(X, 𝒢) (`cohomologyOverFieldIso`, the image of e under those two functors), hence equal dimensions in every degree (`finrank_cohomologyOverField_eq_of_iso`).

For f proper and ℱ, 𝒢 coherent, `eulerCharacteristic_eq_of_iso` gives χ(X, ℱ) = χ(X, 𝒢), comparing the alternating sums term by term. For f proper and X of dimension at most one, `invertibleCurveDegree_eq_of_iso` shows that isomorphic invertible modules have the same degree, the degree being an alternating sum of dimensions of cohomology minus that of the structure sheaf; invertibility is assumed for both modules.

The module docstring also lists the value of the functor on objects and the invariance of the degree of finite locally free sheaves; these are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/EulerCharIso/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 5 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.cohomologyOverFieldFunctor_obj`, `AlgebraicGeometry.curveDegree_eq_of_iso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
