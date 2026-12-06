# Affine comparison of derived pullback with extension of scalars

Module `StacksFrontier.AlgebraicGeometry.Duality.DerivedTilde.AffinePullbackComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a homomorphism f : R ⟶ S of commutative rings, `affinePullbackComparison` gives the natural isomorphism of functors on D(R)

L(Spec f)^*(M̃) ≅ (S ⊗ᴸ_R M)~,

with the locally small models of the derived categories. The functors `tildePullbackComplex` and `extendScalarsTildeComplex` on complexes agree by the ordinary affine pullback isomorphism (`tildePullbackComplexCompQIso`). The comparison `derivedPullbackComplexComparison`, between derived and degreewise pullback, is invertible on K-flat complexes by `isIso_derivedPullbackComplexComparison_app_of_kFlat`. Using K-flat replacements of module complexes and preservation of K-flatness by associated sheaf, `isLeftDerivedFunctor_tildeDerivedPullback` and `isLeftDerivedFunctor_extendScalarsTilde` identify the two derived composites as total left derived functors of the degreewise constructions. Uniqueness of total left derived functors gives the natural isomorphism; the equation pinning it on complexes, which the module docstring lists, is not in the file. Flatness of S over R is not needed; this does not assert the general quasi-coherence theorem for non-affine derived pullback.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/AffinePullbackComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 12 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.KFlatTilde`, `AlgebraicGeometry.affinePullbackComparison_fac`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
