# Quasi-coherence and restriction of scheme-theoretic images

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Closure.ImageQuasicoherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-compact morphism f : X ⟶ Y, the instance `isQuasicoherent_kernel_unitToPushforwardObjUnit` says that the kernel of the map 𝒪_Y ⟶ f_* 𝒪_X is quasi-coherent. The proof factors f through its scheme-theoretic image: the map to the image is scheme-theoretically dominant, so its maps on sections are injective and its unit map is a monomorphism; hence the kernel is that of the unit map of the closed immersion of the image, an affine morphism, for which quasi-coherence is known.

`ker_morphismRestrict_eq_comap`: for quasi-compact f and an open U of Y, the kernel ideal sheaf of f ∣_ U is the restriction to U of that of f.

The module docstring also announces an isomorphism between the scheme-theoretic image of f ∣_ U and the intersection of the image of f with U; the file does not hold it.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01R8](https://stacks.math.columbia.edu/tag/01R8) | `isQuasicoherent_kernel_unitToPushforwardObjUnit` | part (1) |
| [01R8](https://stacks.math.columbia.edu/tag/01R8) | `ker_morphismRestrict_eq_comap` | part (3) |
| [01R8](https://stacks.math.columbia.edu/tag/01R8) | `AlgebraicGeometry.Scheme.Hom.image` | part (2): image as a closed subscheme |
| [01R8](https://stacks.math.columbia.edu/tag/01R8) | `AlgebraicGeometry.Scheme.Hom.ker_apply` | part (2): its ideal on affine opens |
| [01R8](https://stacks.math.columbia.edu/tag/01R8) | `AlgebraicGeometry.Scheme.Hom.support_ker` | part (4): dense underlying image |
| [01R8](https://stacks.math.columbia.edu/tag/01R8) | `AlgebraicGeometry.Scheme.instIsDominantToImageOfQuasiCompact` | part (4): dominance |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 9.5.1 | `AlgebraicGeometry.Scheme.Hom.image` |  |
| EGA | I 9.5.2 | `AlgebraicGeometry.Scheme.Hom.image` |  |
| EGA | I 9.5.3 | `AlgebraicGeometry.Scheme.Hom.image` |  |
| EGA | IV 2.3.2 | `AlgebraicGeometry.Scheme.Hom.image` |  |
| SGA | 3 VIIA 1.3 | `AlgebraicGeometry.Scheme.Hom.ker_apply` | special case |
| EGA | I 9.5.4 | `AlgebraicGeometry.Scheme.Hom.support_ker` | partial |
| EGA | I 9.5.4 | `AlgebraicGeometry.Scheme.instIsDominantToImageOfQuasiCompact` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Closure/ImageQuasicoherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 5 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.imageMorphismRestrictIso`, `AlgebraicGeometry.imageMorphismRestrictIso_hom_fst`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 7 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 2 others belong to declarations left out.
