# An affine criterion for a Koszul-regular ideal sheaf

Module `StacksFrontier.AlgebraicGeometry.KoszulRegularIdealSheaf.Stalkwise`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On an affine open, the private lemma `isKoszulSequenceExactOn_iff_isKoszulRegular` identifies stalkwise exactness in positive degrees of the Koszul complex of a sequence with Koszul regularity in the affine section ring. It reduces the stalkwise condition to Koszul regularity of every germ family and applies `forall_isKoszulRegular_germFamily_iff` (flat base change one way, locality on the spectrum the other).

The theorem `isKoszulRegularIdealSheaf_iff_affine` characterizes a stalkwise Koszul-regular ideal sheaf by the existence, around every point in the support of the quotient, of an affine neighbourhood with a finite sequence generating the ideal there and Koszul regular in its ring of sections. The proof shrinks the local witnesses with the affine basis and transports generation and exactness. This is the Koszul-regular case of Tag 063G.

The agreement over an affine open of the sheaf-exactness and stalkwise forms of Koszul-regularity, announced in the module docstring, is not in this file.

Stacks Project, Tag 063D, Tag 063G and Tag 063J.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [063G](https://stacks.math.columbia.edu/tag/063G) | `isKoszulRegularIdealSheaf_iff_affine` | koszul_regular |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/KoszulRegularIdealSheaf/Stalkwise.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.KoszulRegularIdealSheaf.isKoszulRegularSequenceOn_iff_isKoszulSequenceExactOn`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
