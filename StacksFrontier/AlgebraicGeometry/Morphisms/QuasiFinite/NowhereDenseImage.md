# Images of nowhere dense subsets under quasi-finite morphisms

Module `StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.NowhereDenseImage`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.isNowhereDense_image_of_quasiFinite` says that a closed nowhere dense subset T ⊆ Y has nowhere dense image under `f : Y ⟶ X` locally of finite type, locally quasi-finite and quasi-compact. The image itself is not asserted closed.

On an affine open of X, quasi-compactness gives a finite affine cover of its preimage, reducing to morphisms between affine schemes. In the affine case, factor f as an open immersion followed by a finite map. The image is contained in the finite image of the nowhere dense closure of the intermediate image. Taking the finite union and testing on the target opens gives the result.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03J2](https://stacks.math.columbia.edu/tag/03J2) | `isNowhereDense_image_of_quasiFinite` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/QuasiFinite/NowhereDenseImage.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
