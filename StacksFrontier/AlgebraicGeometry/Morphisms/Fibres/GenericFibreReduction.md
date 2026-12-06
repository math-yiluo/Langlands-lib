# Reduction commutes with passage to a generic fibre

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.GenericFibreReduction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of schemes, the fibre of the reduced source over a generic point of a component of the base is the reduction of the original fibre.

`AlgebraicGeometry.comap_nilradical_fiberι` takes a morphism f from X to Y and a point η in `genericPoints Y`. It states that the pullback of the nilradical ideal sheaf of X along the inclusion of the fibre at η equals the nilradical ideal sheaf of that fibre. Thus the conclusion identifies the two closed subschemes via their defining ideals.

The local ring of Y at η has a unique prime. Its spectrum maps to Y by a flat preimmersion, and pulling the reduced source back along it preserves reducedness, since the relevant flat surjective local maps on stalks are isomorphisms. The resulting reduced scheme maps to the residue-field spectrum because its structure map kills the nilradical of the local ring. The pullback identities identify this scheme with the fibre of the reduction. Its inclusion into the original fibre is a closed immersion with full support, so its kernel is the fibre’s nilradical.

The hypothesis means that η is generic in an irreducible component of Y, and allows a reducible or nonreduced base.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [054Z](https://stacks.math.columbia.edu/tag/054Z) | `comap_nilradical_fiberι` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/GenericFibreReduction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
