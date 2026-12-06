# Cohomology over an affine base as sections of higher direct images

Module `StacksFrontier.AlgebraicGeometry.Cohomology.AffineBase`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X ⟶ S` be quasi-compact and quasi-separated with `S` affine. For a quasi-coherent module `F` on `X`, `cohomologyIsoSectionsRightDerivedPushforward` (Tag 01XK) identifies `H^q(X,F)`, viewed as a module over `Γ(S,𝒪_S)` by restriction of scalars, with `Γ(S,R^q f_*F)`. The isomorphism is natural on the full subcategory of quasi-coherent modules and is formulated for every integer `q`. It uses the library's `rightDerivedPlus`, and negative degrees vanish on both sides; the natural-number-indexed version, with Mathlib's `rightDerived`, is `sectionsRightDerivedPushforwardIso`.

`pushforwardSectionsIso` provides the underived comparison for any morphism: global sections of a pushforward are global sections on the source with scalars restricted along the structure map. For the derived comparison, global sections on the affine target are right acyclic on quasi-coherent modules by affine cohomology vanishing (`rightAcyclic_sectionsFunctor_of_isQuasicoherent`). The pushforwards of the terms of an injective resolution are acyclic for those sections, and the higher direct images of `F` are quasi-coherent, hence acyclic as well. It follows that taking global sections preserves the relevant left homology of the pushed-forward resolution (`preservesLeftHomologyOf_pushforward_injectiveResolution`). Together with exactness of scalar restriction, this gives the natural isomorphism without requiring `f` to be affine.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01XK](https://stacks.math.columbia.edu/tag/01XK) | `cohomologyIsoSectionsRightDerivedPushforward` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 1.4.14 | `cohomologyIsoSectionsRightDerivedPushforward` | affine base, Z=point |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Cohomology/AffineBase.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
