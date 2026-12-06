# Normality of a scheme through its local rings

Module `StacksFrontier.AlgebraicGeometry.Variety.Geometrically.NormalTFAE`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file uses stalk and affine tests for normal schemes to characterize geometric normality over a field. `IsNormal` is this library's class (from `StacksFrontier.AlgebraicGeometry.Properties.Normal`): every local ring is an integrally closed domain.

- `AlgebraicGeometry.isNormal_iff_stalk_isNormalRing` says that a scheme Y is normal exactly when each of its local rings satisfies Mathlib's `IsNormalRing`. A local ring is a normal ring exactly when it is an integrally closed domain, so this restates `isNormal_iff_stalk_normal`.
- `isNormal_of_iso` transports normality along an isomorphism of schemes Y ≅ Z, using the isomorphisms it induces on local rings.

For a scheme over a field k, `geometricallyNormal_tfae` equates the geometric normality predicate with five tests: normality after every field extension, after every finitely generated field extension, after every finite purely inseparable extension, geometric normality of every affine section algebra, and normality after base change to the perfect closure of k inside its algebraic closure.

Base change of an affine open has section ring the tensor product with the extension field. The affine tests reduce the finite purely inseparable and perfect-closure cases to the corresponding ring criteria. A separate `isNormal_spec_iff` identifies normality of an affine spectrum with normality of its ring.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [038O](https://stacks.math.columbia.edu/tag/038O) | `geometricallyNormal_tfae` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Geometrically/NormalTFAE.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
