# Relative spectrum by gluing spectra of sections

Module `StacksFrontier.AlgebraicGeometry.AffineAlgebraEquivalence2.RelativeSpec`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a sheaf of commutative 𝒪_S-algebras, an object of `Stacks.RelativeSpec.AlgebraSheaf S`. `specSectionsFunctor` sends an affine open U of S to Spec A(U), with arrows induced by the restriction maps `secRes` (`secRes_id`, `secRes_comp`). When A is quasi-coherent, `specSectionsToBase` maps Spec A(U) to the open subscheme U through the structure map of A and the isomorphism Spec Γ(S, U) ≅ U. Its naturality squares are cartesian by `Stacks.RelativeSpec.isPullback_specMap_restriction` (tag 01LN), applied to the datum `situation`. `relativeSpecGluingData` is the resulting relative gluing datum over the directed affine cover of S, whose index is read as an affine open by `coverOpen`, and `relativeSpec` and `relativeSpecToBase` give the glued scheme and its map to S.

The preimage of an affine open U is the range of the open immersion from Spec A(U), hence affine (`isAffineOpen_preimage_toBase`, `isAffineOpen_preimage_relativeSpecToBase`). The affine opens form a basis, so the instance `isAffineHom_relativeSpecToBase` makes the structure morphism affine.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01LX](https://stacks.math.columbia.edu/tag/01LX) | `isAffineOpen_preimage_relativeSpecToBase` | affine_inverse_image |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 I 4.2 | `isAffineOpen_preimage_relativeSpecToBase` | Spec(A) affine over S |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineAlgebraEquivalence2/RelativeSpec.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 13 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AffineAlgebraEquivalence.relativeSpecAffineOver`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
