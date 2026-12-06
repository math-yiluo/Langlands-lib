# Finite presentation, support and blowup of the composite centre

Module `StacksFrontier.AlgebraicGeometry.Blowup.CompositeCentre`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For two ideal sheaves `I` and `J` on a scheme, `finitePresentation_mul_subschemeι` (the finite-presentation clause of Tag 080B) shows that the closed subscheme for `I * J` is finitely presented if the closed immersion for `I` is finitely presented and the ideals of `J` on affine opens are finitely generated. On each affine open this is finite generation of a product of finitely generated ideals.

## Support and comparison of blowups

`supportSet_mul_eq_union_image_comap` expresses the support of `I * J` as the support of `I` together with the image of the support of the inverse image of `J` on the first blowup `b : Bl_I X ⟶ X`. Indeed `b` is an isomorphism off the support of `I` (Tag 02OS), hence surjective there. The support of each power of the exceptional ideal `E` lies over that of `I`, with empty support for the zeroth power.

If the inverse image of `J` equals `E ^ d * Z'` for a second centre `Z'` on the first blowup, `supportSet_mul_eq_union_image` identifies the support of `I * J` as the union of the support of `I` and `b(Supp Z')`. Under the same hypothesis `nonempty_blowUpCompositionIso` gives an isomorphism over `X` from the successive blowup to the blowup of `I * J`. The product formula for blowups (Tag 080A, `blowUpMulIso`) reduces this to removing the factor `E ^ d` from the second centre: it is an effective Cartier divisor, so its blowup is an isomorphism (Tag 0807), and the base change of blowups (Tag 0805) transports the second centre along that isomorphism. These last two results take the factorization as an input rather than constructing it.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [080B](https://stacks.math.columbia.edu/tag/080B) | `finitePresentation_mul_subschemeι` | the centre Y is of finite presentation. Y is the explicit product I * J of \ the first centre with the second-centre ideal that Stacks Lemma 31.32.5, Tag 0803, supplies, \ and a product of a finitely presented centre with a centre of finite type is finitely \ presented |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/CompositeCentre.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 7 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.comap_eq_exceptionalIdeal_pow_one_mul_top`, `AlgebraicGeometry.image_supportSet_subset_supportSet`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
