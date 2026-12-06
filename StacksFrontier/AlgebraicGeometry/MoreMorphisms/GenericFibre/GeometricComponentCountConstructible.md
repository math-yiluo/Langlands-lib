# Constructibility of the count of geometric irreducible components

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.GeometricComponentCountConstructible`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Assume the conclusions of Tags 0554 and 0559 as the hypotheses `IrreducibleComponentsLowerBoundAfterShrinking` and `GeometricallyIrreducibleAfterShrinking`. Then, for a finitely presented morphism, each level set, for a value in `ℕ∞`, of the number of geometric irreducible components of the fibres is locally constructible (`AlgebraicGeometry.isLocallyConstructible_geometricIrreducibleComponentCount_fiber`, Tag 055B granted those inputs). Over an affine base Spec R, `AlgebraicGeometry.exists_noetherian_model` writes the morphism, up to isomorphism over Spec R, as the base change of a finitely presented morphism over a Noetherian base Y₀, the spectrum of a subalgebra of R generated over ℤ by a finite subset; it descends the morphism along the limit of these spectra. On Y₀, generic constancy on the closure of each point (Tag 055A granted the two hypotheses) gives constructibility of the level sets. The count is unchanged under base change, so one pulls back the level sets and works locally on affine opens of the target.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/GeometricComponentCountConstructible.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
