# Immersions of quasi-affine schemes into relative affine space

Module `StacksFrontier.AlgebraicGeometry.Morphisms.ImmersionsAndAffine.AffineSpaceImmersion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A locally finite-type morphism f : X ⟶ S with quasi-affine source factors through an immersion into some finite-dimensional affine space over its target (`exists_immersion_affineSpace`); the coordinates are indexed by `ULift (Fin n)`. Use a finite cover of the source by affine basic opens from global functions chosen to map into affine target opens. On each basic open take finitely many algebra generators over the corresponding target section ring, clearing denominators to represent them by global functions. Incorporating the denominators themselves gives one global finite family of coordinates. The resulting map is a closed immersion on suitable basic charts of the ambient affine space, giving the claimed immersion. It need not be closed in all of affine space.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [04II](https://stacks.math.columbia.edu/tag/04II) | `exists_immersion_affineSpace` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/ImmersionsAndAffine/AffineSpaceImmersion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
