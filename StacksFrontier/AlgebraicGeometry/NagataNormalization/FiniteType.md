# Nagata schemes under locally finite type maps

Module `StacksFrontier.AlgebraicGeometry.NagataNormalization.FiniteType`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If `f : X → S` is locally of finite type and S is Nagata, then X is Nagata (`AlgebraicGeometry.isNagataScheme_of_locallyOfFiniteType`). Choose a Nagata affine neighbourhood of each image point and an affine neighbourhood of the source point inside its inverse image. The latter's ring is of finite type over the former's, hence Nagata by the finite-type stability of Nagata rings.

`AlgebraicGeometry.isNagataScheme_spec_of_field` gives the Nagata property for the spectrum of a field, from the property for fields as rings. Combining these two statements, a scheme locally of finite type over any field is Nagata (`AlgebraicGeometry.isNagataScheme_of_locallyOfFiniteType_over_field`).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [035A](https://stacks.math.columbia.edu/tag/035A) | `isNagataScheme_of_locallyOfFiniteType` | nagata |
| [035B](https://stacks.math.columbia.edu/tag/035B) | `isNagataScheme_of_locallyOfFiniteType_over_field` | field |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 7.7.2 | `isNagataScheme_of_locallyOfFiniteType` | finite type stability |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/NagataNormalization/FiniteType.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
