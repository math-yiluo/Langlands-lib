# H-projectivity over a base with an ample invertible module

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Projective.QuasiProjectiveOverAmpleBase`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Suppose `f : X ⟶ S` is quasi-projective and `S` is equipped with an ample invertible module `M`. Then `exists_isAmple_of_isQuasiProjective` gives an ample invertible module on `X`: tensor a relatively ample module for `f` with the pullback of a sufficiently high tensor power of `M`.

For an arbitrary base, `isHQuasiProjective_of_exists_isAmple` turns a finite type morphism (locally of finite type and quasi-compact) with an ample invertible module on its source into an H-quasi-projective morphism. Ampleness gives an immersion into projective space over `S`; quasi-compactness of `f` and separatedness of the projection make the immersion quasi-compact. Combining these two steps gives `isHQuasiProjective_of_isQuasiProjective` over the ample base.

`StacksIsProjective.isQuasiProjective_and_isProper` says that a projective morphism is quasi-projective and proper, with no hypothesis on the base. Over the ample base, `isProjectiveMorphism_of_isProjective` upgrades projectivity to H-projectivity by combining H-quasi-projectivity and properness. These two upgrades are the assertions of Tag 087S; the five-way characterization of quasi-projectivity mentioned in the module introduction is not stated here.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [087S](https://stacks.math.columbia.edu/tag/087S) | `isHQuasiProjective_of_isQuasiProjective` | part (2) |
| [087S](https://stacks.math.columbia.edu/tag/087S) | `isProjectiveMorphism_of_isProjective` | part (1) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Projective/QuasiProjectiveOverAmpleBase.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 5 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_isRelativelyVeryAmple_of_immersion_projectiveBundle`, `AlgebraicGeometry.isQuasiProjective_of_isHQuasiProjective`, `AlgebraicGeometry.isQuasiProjective_tfae_of_exists_isAmple`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.IsProjective.isQuasiProjective_and_isProper` is `AlgebraicGeometry.StacksIsProjective.isQuasiProjective_and_isProper` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
