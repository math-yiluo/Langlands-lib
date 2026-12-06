# Equivalences for finite-type maps from a field spectrum

Module `StacksFrontier.AlgebraicGeometry.Morphisms.FiniteType.SpecField`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `f : Spec k ⟶ S` with k a field, `finiteType_specField_tfae` gives four equivalent conditions: f is of finite type (locally of finite type and quasi-compact); it is locally of finite type; some affine neighbourhood of its image has a finite coordinate-ring map to k; and the image point is closed in some affine neighbourhood and the field map induced by f makes k a finite extension of that point’s residue field.

Quasi-compactness is automatic because the source has one point. From a locally finite-type map, shrink an affine neighbourhood to a principal open by the localization result for a finitely generated field over the image of the coordinate ring. On an affine neighbourhood, the morphism factors through the spectrum of the image point's residue field. Finiteness forces a closed image and a finite residue extension; conversely the residue-point map is a closed immersion on that neighbourhood when the point is closed, and then composition gives finiteness. Closedness is only required in the chosen open, not in all of S.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01TA](https://stacks.math.columbia.edu/tag/01TA) | `finiteType_specField_tfae` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/FiniteType/SpecField.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
