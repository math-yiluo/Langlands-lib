# Functoriality of scheme-theoretic images

Module `StacksFrontier.AlgebraicGeometry.SchemeTheoreticImage.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a square of schemes `x : X ⟶ A`, `y : Y ⟶ B`, `f : X ⟶ Y`, `g : A ⟶ B` with `x ≫ g = f ≫ y`, `Scheme.Hom.stacksImageMap` gives `x.image ⟶ y.image`, the lift of `x.imageι ≫ g` through the closed immersion `y.imageι`: the kernel ideal of `y` is contained in that of `f ≫ y = x ≫ g`.

`stacks_imageMap_imageι` and `stacks_toImage_imageMap` give compatibility with the image inclusions and the maps to the images. Since its composite with `y.imageι` is `x.imageι ≫ g`, the induced map is proper if `g` is proper (`isProper_imageMap`), and affine if `g` is affine (`isAffineHom_imageMap`).

`stacks_isNoetherian_of_locallyOfFiniteType`: a quasi-compact, locally finite type morphism to a Noetherian scheme has Noetherian source. Its closed-immersion case `isNoetherian_of_isClosedImmersion` yields the instance `isNoetherian_image` for any morphism to a Noetherian scheme.

The module docstring also announces functoriality of the image map, the case of an isomorphism `g`, inheritance of other properties and a minimality statement; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01T6](https://stacks.math.columbia.edu/tag/01T6) | `stacks_isNoetherian_of_locallyOfFiniteType` | Noetherian case: `f` quasi-compact and locally of finite type, `Y` Noetherian |
| [01R9](https://stacks.math.columbia.edu/tag/01R9) | `stacksImageMap` |  |
| [01R9](https://stacks.math.columbia.edu/tag/01R9) | `stacks_imageMap_imageι` |  |
| [01R9](https://stacks.math.columbia.edu/tag/01R9) | `stacks_toImage_imageMap` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 6.1.4 | `isNoetherian_of_isClosedImmersion` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SchemeTheoreticImage/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 10 are kept. The 8 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Hom.exists_isClosedImmersion_comp_eq_imageι`, `AlgebraicGeometry.Scheme.Hom.imageIsoOfIsIso`, `AlgebraicGeometry.Scheme.Hom.imageIsoOfIsIso_hom`, `AlgebraicGeometry.Scheme.Hom.imageIsoOfIsIso_inv`, `AlgebraicGeometry.Scheme.Hom.imageMap_comp`, `AlgebraicGeometry.Scheme.Hom.imageMap_id`, `AlgebraicGeometry.Scheme.Hom.isClosedImmersion_imageMap`, `AlgebraicGeometry.Scheme.Hom.locallyOfFiniteType_imageMap`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.Scheme.Hom.imageMap` is `AlgebraicGeometry.Scheme.Hom.stacksImageMap` here; `AlgebraicGeometry.Scheme.Hom.imageMap_imageι` is `AlgebraicGeometry.Scheme.Hom.stacks_imageMap_imageι` here; `AlgebraicGeometry.Scheme.Hom.imageMap_imageι_assoc` is `AlgebraicGeometry.Scheme.Hom.stacks_imageMap_imageι_assoc` here; `AlgebraicGeometry.Scheme.Hom.toImage_imageMap` is `AlgebraicGeometry.Scheme.Hom.stacks_toImage_imageMap` here; `AlgebraicGeometry.Scheme.Hom.toImage_imageMap_assoc` is `AlgebraicGeometry.Scheme.Hom.stacks_toImage_imageMap_assoc` here; `AlgebraicGeometry.isNoetherian_of_locallyOfFiniteType` is `AlgebraicGeometry.stacks_isNoetherian_of_locallyOfFiniteType` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
